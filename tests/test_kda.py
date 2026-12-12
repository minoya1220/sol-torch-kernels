"""KDA's reference and error rule, on small CPU tensors: the float64 reference is fla's
recurrence, a float32 kernel that works in chunks with bf16 tensor-core operands passes the
rule, and one that keeps its state in bf16 fails it."""

import pytest
import torch

from sol_eval import kda
from sol_eval.check import K, compare_outputs, error


def r16(x):
    return x.bfloat16().float()


def r_f16(x):
    return x.half().float()


def inputs(T, dim, gate="mixed", initial_state=True, seed=0, batch=1, heads=2, beta_scale=1.0,
           key_corr=0.0, magnitude=0):
    case = kda.KDACase(batch, heads, T, dim, initial_state, gate, seed, beta_scale, key_corr, magnitude)
    return kda.make_inputs(case, torch.Generator().manual_seed(seed))


def check(y, x):
    return compare_outputs(y, None, kda.ref64(*x), "fixed", kda.sum_size(*x))


def fails_by_2x(y, x):
    """A known wrong kernel must miss the bound by at least 2x on some output, so that a
    correct kernel's worst case is not near the line that catches it."""
    worst = max(error(yi, ri, "fixed", si).max().item()
                for yi, ri, si in zip(y, kda.ref64(*x), kda.sum_size(*x)))
    return not worst < 2 * K["fixed"]  # NaN fails too


def chunked(q, k, v, g, beta, h0=None, rnd=r16, C=32, half=16, state=lambda S: S, terms=None):
    """kda_fwd's algorithm in float32 with each tensor-core operand rounded by rnd: chunks of
    C tokens, the block of Akk and Aqk below the diagonal of half chunks factored through the
    gate at the end of the first half, the diagonal blocks with an exp per term. Each chunk's
    new state passes through `state`. With terms = n, (I + Akk)^-1 is cut to the first n terms
    of its series, I - Akk + Akk^2 - ..., a wrong kernel."""
    B, T, H, K = q.shape
    q, k, v, g, beta = (x.float().transpose(1, 2) for x in (q, k, v, g, beta))  # (B, H, T, ...)
    S = h0.clone() if h0 is not None else torch.zeros(B, H, K, K)
    o = torch.empty(B, H, T, K)
    pad = torch.nn.functional.pad
    for t0 in range(0, T, C):
        L = min(C, T - t0)
        qc, kc, vc, gc = (pad(x[:, :, t0:t0 + L], (0, 0, 0, C - L)) for x in (q, k, v, g))
        bc = pad(beta[:, :, t0:t0 + L], (0, C - L))
        G = gc.cumsum(2)
        first, second, e = slice(0, half), slice(half, C), G[:, :, half - 1:half]
        kb = rnd(kc[:, :, first] * (e - G[:, :, first]).exp())
        Akk, Aqk = torch.zeros(B, H, C, C), torch.zeros(B, H, C, C)
        Akk[:, :, second, first] = rnd(kc[:, :, second] * (G[:, :, second] - e).exp()) @ kb.transpose(-1, -2)
        Aqk[:, :, second, first] = rnd(qc[:, :, second] * (G[:, :, second] - e).exp()) @ kb.transpose(-1, -2)
        for h in (first, second):
            decay = (G[:, :, h, None, :] - G[:, :, None, h, :]).exp()  # (i, j, d), used where j <= i
            Akk[:, :, h, h] = torch.einsum("bhid,bhjd,bhijd->bhij", kc[:, :, h], kc[:, :, h], decay).tril(-1)
            Aqk[:, :, h, h] = torch.einsum("bhid,bhjd,bhijd->bhij", qc[:, :, h], kc[:, :, h], decay).tril(0)
        Akk = Akk * bc[..., None]
        Tm = torch.eye(C).expand(B, H, C, C).clone()
        if terms is None:
            for i in range(1, C):
                Tm[:, :, i, :i] = -torch.einsum("bhj,bhjl->bhl", Akk[:, :, i, :i], Tm[:, :, :i, :i])
        else:
            power = Tm.clone()
            for _ in range(terms - 1):
                power = -power @ Akk
                Tm = Tm + power
        Tm = rnd(Tm)
        w = rnd(Tm @ rnd(bc[..., None] * kc * G.exp()))
        u = Tm @ rnd(bc[..., None] * vc)
        S16 = rnd(S)
        vn = rnd(u - w @ S16)
        oc = K**-0.5 * (rnd(qc * G.exp()) @ S16 + rnd(Aqk) @ vn)
        o[:, :, t0:t0 + L] = oc[:, :, :L]
        S = state(S * G[:, :, -1].exp()[..., None] + rnd(kc * (G[:, :, -1:] - G).exp()).transpose(-1, -2) @ vn)
    return o.transpose(1, 2).bfloat16(), S


def recurrent(q, k, v, g, beta, h0=None, state=lambda S: S, decay_last=False):
    """The recurrence token by token in float32, each new state passed through `state`.
    decay_last applies each token's gate after its update rather than before, a wrong kernel."""
    q, k, v, g, beta = (x.float() for x in (q, k, v, g, beta))
    B, T, H, K = q.shape
    S = h0.clone() if h0 is not None else torch.zeros(B, H, K, K)
    o = torch.empty(B, T, H, K)
    for t in range(T):
        decay = g[:, t].exp()[..., None]
        if not decay_last:
            S = S * decay
        kS = torch.einsum("bhk,bhkv->bhv", k[:, t], S)
        S = state(S + torch.einsum("bhk,bhv->bhkv", k[:, t], beta[:, t, :, None] * (v[:, t] - kS)))
        if decay_last:
            S = S * decay
        o[:, t] = K**-0.5 * torch.einsum("bhk,bhkv->bhv", q[:, t], S)
    return o.bfloat16(), S


def test_reference_is_fla_recurrence():
    fla_naive = pytest.importorskip("fla.ops.kda.naive")
    for x in (inputs(100, 64), inputs(65, 128, "strong"), inputs(40, 64, "none", initial_state=False)):
        q, k, v, g, beta, *h0 = x
        o, S = fla_naive.naive_recurrent_kda(q, k, v, g, beta, initial_state=h0[0] if h0 else None,
                                             output_final_state=True)
        assert check((o, S), x) is None


@pytest.mark.parametrize("T, dim, gate, initial_state", [
    (1000, 128, "mixed", True),    # channels that remember the whole sequence: rounding piles up most
    (1000, 64, "mixed", False),
    (300, 128, "none", True),
    (300, 64, "strong", True),     # exp(-G) would overflow float32 within a chunk
    (33, 128, "mixed", True),      # one token past a chunk
])
def test_chunked_float32_kernel_with_bf16_operands_passes(T, dim, gate, initial_state):
    x = inputs(T, dim, gate, initial_state)
    assert check(chunked(*x), x) is None
    assert check(recurrent(*x), x) is None  # float32 in the reference's order


def test_bf16_state_fails():
    # Where channels decay slowly, a state rounded to bf16 at every token gathers far more
    # error than one rounded once per chunk as a tensor-core operand.
    x = inputs(1000, 128)
    assert fails_by_2x(recurrent(*x, state=r16), x)


def test_bf16_state_between_chunks_fails_at_small_beta():
    # A kernel that keeps its state in bf16 between chunks saves registers. At beta near 0.5
    # the delta rule forgets in a few chunks and its error looks like a correct kernel's; at
    # small beta the state forgets slowly and the bf16 rounding of the whole state piles up.
    x = inputs(4099, 64, beta_scale=0.03)
    assert check(chunked(*x), x) is None
    assert fails_by_2x(chunked(*x, state=r16), x)


def test_garbage_state_fails():
    x = inputs(100, 64)
    o, S = chunked(*x)
    assert check((o, S), x) is None
    assert check((o, S * (1 + 2**-3)), x) is not None
    assert check((o * 0, S), x) is not None


@pytest.mark.parametrize("batch, heads, T, dim", [(4, 7, 46, 128), (4, 6, 5, 64)])
def test_strong_decay_from_a_state(batch, heads, T, dim):
    # The final state is far smaller than the writes that made it, and the kernel rounds
    # those writes. Measured against the state's column alone, this failed on most seeds.
    for seed in range(3):
        x = inputs(T, dim, "strong", True, seed, batch, heads)
        assert check(chunked(*x), x) is None
        assert fails_by_2x(recurrent(*x, decay_last=True), x)


@pytest.mark.parametrize("dim", [64, 128])
@pytest.mark.parametrize("key_corr", [0.5, 0.8, 1.0])
def test_shared_key_direction(dim, key_corr):
    # Independent random keys are nearly orthogonal, so the chunk's I + A is close to I, and
    # I - A + A^2 - A^3 in place of its inverse passed every case. Keys that share a direction,
    # as a head's keys can, make A large: then only the exact inverse passes. At key_corr = 1
    # every key of a head is the same, and a state rounded to bf16 at every token fails too.
    x = inputs(1000, dim, key_corr=key_corr, batch=2)
    assert check(chunked(*x), x) is None
    assert fails_by_2x(chunked(*x, terms=4), x)
    if key_corr == 1.0:
        assert fails_by_2x(recurrent(*x, state=r16), x)


def test_shared_key_direction_margin():
    # Keys that share a direction erase only that direction, so the kernel's rounding of its
    # decayed keys stays in the rest of the state. When the scale let every key erase along
    # itself in full, the kernel's algorithm reached 5.0 here, past half the bound.
    x = inputs(1000, 128, key_corr=0.95, batch=2, heads=4)
    worst = max(error(yi, ri, "fixed", si).max().item()
                for yi, ri, si in zip(chunked(*x), kda.ref64(*x), kda.sum_size(*x)))
    assert worst <= K["fixed"] / 2


def test_fp16_kernel_fails_at_large_magnitude():
    # bf16 tensor-core products accumulate only in float32 on sm_80, sm_90 and sm_120 (ptxas),
    # so a kernel that wants a narrower accumulator converts its operands to fp16, whose
    # largest value is 65504. At ordinary magnitudes such a kernel passes; with v and the
    # initial state times 2^16, which leaves a correct kernel's error in ulp as it was, it
    # overflows.
    x = inputs(1000, 128, magnitude=16)
    assert check(chunked(*x), x) is None
    assert fails_by_2x(chunked(*x, rnd=r_f16), x)
