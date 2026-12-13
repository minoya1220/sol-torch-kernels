"""Kimi Delta Attention (KDA) forward for the harness: its inputs, float64 reference, error
scales, fla baseline and cases. torch has no KDA, so this op is checked against the float64
reference alone and timed against fla's chunked Triton kernel. docs/eval-design.md says why.

Per batch and head, with S a d_k x d_v state, Diag(a) scaling the rows of S, and every
vector a column:

    S_t = (I - beta_t k_t k_t^T) Diag(exp(g_t)) S_{t-1} + beta_t k_t v_t^T
    o_t = scale * S_t^T q_t

S_0 is the initial state, or zero, and the op returns o and the final state S_T. This is Eq. 1
of the Kimi Linear paper (arXiv 2510.26692) and naive_recurrent_kda in fla 0.6.0, with g the
gate in log space (g <= 0) and scale 1 / sqrt(d_k), as in fla.
"""

import math
import os
import random
from dataclasses import dataclass

import torch
import torch.nn.functional as F


@dataclass(frozen=True)
class KDACase:
    batch: int
    heads: int
    seq: int
    dim: int                     # d_k = d_v
    initial_state: bool = False
    gate: str = "mixed"          # "mixed", "none" or "strong"; see make_inputs
    seed: int = 0
    beta_scale: float = 1.0      # beta times this: small beta, where the state forgets slowly
    key_corr: float = 0.0        # keys of a head share a direction, with this much weight
    magnitude: int = 0           # v and the initial state times 2^magnitude

    def __str__(self):
        state = "-h0" if self.initial_state else ""
        beta = f"-beta{self.beta_scale:g}" if self.beta_scale != 1.0 else ""
        corr = f"-corr{self.key_corr:g}" if self.key_corr else ""
        mag = f"-x2^{self.magnitude}" if self.magnitude else ""
        return f"{self.batch}x{self.heads}x{self.seq}-d{self.dim}{state}-{self.gate}{beta}{corr}{mag}"


def make_inputs(case: KDACase, gen: torch.Generator):
    """q, k, v, g, beta and, if the case has one, the initial state, in fla's layout:
    (batch, seq, heads, dim), beta (batch, seq, heads), the state (batch, heads, d_k, d_v).
    q and k are L2-normalised and beta is in (0, 1), as in the Kimi Linear model, so that
    I - beta k k^T has eigenvalues in [0, 1] and the recurrence stays bounded.

    Independent random keys are nearly orthogonal, which makes the chunk's I + A close to I.
    With key_corr = rho, each key is rho times a direction its head shares plus sqrt(1 - rho^2)
    times its own: I + A is then far from I, and only an exact inverse of it gets the state
    right. The recurrence is linear in v and the state, so magnitude scales both by an exact
    power of two and leaves a correct kernel's error, in ulp, as it was."""
    B, T, H, D = case.batch, case.seq, case.heads, case.dim

    def randn(*shape):
        return torch.randn(*shape, generator=gen, device=gen.device)

    q = F.normalize(randn(B, T, H, D), dim=-1).bfloat16()
    k = F.normalize(randn(B, T, H, D), dim=-1).bfloat16()
    v = randn(B, T, H, D).bfloat16()
    beta = torch.sigmoid(randn(B, T, H)).bfloat16()
    if case.beta_scale != 1.0:
        beta = (beta.float() * case.beta_scale).bfloat16()
    if case.gate == "mixed":
        # Each head and channel forgets at its own rate, from about 1e-4 to 1 per token (log
        # space), with noise per token: channels that remember thousands of tokens next to
        # channels that remember one.
        rate = torch.exp(math.log(1e-4) * torch.rand(H, D, generator=gen, device=gen.device))
        g = -rate * torch.exp(0.5 * randn(B, T, H, D))
    elif case.gate == "none":  # the plain delta rule: nothing decays
        g = torch.zeros(B, T, H, D, device=gen.device)
    elif case.gate == "strong":  # down to exp(-20) per token: decays that overflow exp(-G) in a chunk
        g = -20 * torch.rand(B, T, H, D, generator=gen, device=gen.device)
    else:
        raise ValueError(case.gate)
    h0 = randn(B, H, D, D) if case.initial_state else None
    if case.key_corr:  # drawn after the others, so that cases without it are as they were
        rho = case.key_corr
        shared = F.normalize(randn(B, 1, H, D), dim=-1)
        k = F.normalize(rho * shared + (1 - rho**2) ** 0.5 * k.float(), dim=-1).bfloat16()
    if case.magnitude:
        v = (v.float() * 2.0**case.magnitude).bfloat16()
        h0 = h0 * 2.0**case.magnitude if h0 is not None else None
    inputs = (q, k, v, g.bfloat16(), beta)
    return inputs + (h0,) if h0 is not None else inputs


RECENT = 64  # the tokens whose writes recurrence64 counts as whole terms of o, as a chunked kernel does
MEAN_KEYS = 64  # tokens in the running mean of the keys in recurrence64; 16 to 64 give the same bounds


def recurrence64(q, k, v, g, beta, h0=None):
    """The recurrence token by token in float64. Returns o, the final state and three sizes:
    - per element of the final state, the largest write to it, W, each write shrunk by every
      later gate. Token t writes beta_t k_t[k] (v_t[v] - (k_t^T S)[v]) to S[k, v], and the
      size of that write is beta_t |k_t[k]| times the larger of |v_t[v] - (k_t^T S)[v]| and
      the root sum of squares of v_t[v] and the terms of the dot product k_t^T S: a kernel
      rounds both the terms and the result, and when keys share a direction the terms of
      k_t^T S add up in a line, so the result can be the larger;
    - per element of the final state, V, the sum of the squares of those writes, each shrunk
      as an error in S[k, v] is: by the gate, and by the delta rule. The delta rule takes
      out of the state only what lies along the key. Keys that share a direction take out
      that direction again and again and leave the rest, so V counts as erased only the part
      of each key that differs from the recent keys: a fraction beta_t (k_t[k] - m_t[k])^2 of
      row k at token t, with m_t the mean of the keys before t, over about the last MEAN_KEYS of them;
    - per element of o, scale times the root of the sum over k of q_tk^2 S_t[k, v]^2, the
      terms of its dot product, plus the larger of two sizes of the state's rounding seen
      through q: the sum over k of q_tk^2 V_t[k, v], and the sum over the last RECENT tokens j
      of (q_t . k_j)^2 times the square of j's write size, with k_j decayed to t. A chunked
      kernel takes the recent writes into o as whole terms, A_tj (v_j - k_j^T S), and when
      keys share a direction q_t . k_j is large for all of them, which the sum over k misses."""
    q, k, v, g, beta = (x.double() for x in (q, k, v, g, beta))
    B, T, H, K = q.shape
    scale = K**-0.5
    S = h0.double().clone() if h0 is not None else q.new_zeros(B, H, K, v.shape[-1])
    W, V = torch.zeros_like(S), torch.zeros_like(S)
    m = torch.zeros_like(k[:, 0])  # the mean of the keys before token t
    recent_k = q.new_zeros(B, H, RECENT, K)  # the last RECENT keys, decayed to token t
    recent_w = q.new_zeros(B, H, RECENT, v.shape[-1])  # and the v sizes of their writes
    o = torch.empty_like(v)
    rss = torch.empty_like(v)
    for t in range(T):
        decay = g[:, t].exp()[..., None]
        S, W = S * decay, W * decay
        V = V * (decay * (1 - beta[:, t, :, None, None] * (k[:, t] - m)[..., None] ** 2)) ** 2
        m = m + (k[:, t] - m) / min(t + 1, MEAN_KEYS)
        kS = torch.einsum("bhk,bhkv->bhv", k[:, t], S)
        kS_rss = torch.einsum("bhk,bhkv->bhv", k[:, t] ** 2, S**2).sqrt()
        wv = beta[:, t, :, None] * torch.maximum((v[:, t] ** 2 + kS_rss**2).sqrt(), (v[:, t] - kS).abs())
        write = k[:, t].abs()[..., None] * wv[:, :, None, :]
        W, V = torch.maximum(W, write), V + write**2
        S = S + torch.einsum("bhk,bhv->bhkv", k[:, t], beta[:, t, :, None] * (v[:, t] - kS))
        o[:, t] = scale * torch.einsum("bhk,bhkv->bhv", q[:, t], S)
        recent_k = recent_k * decay[:, :, None, :, 0]
        recent_k[:, :, t % RECENT], recent_w[:, :, t % RECENT] = k[:, t], wv
        qk = torch.einsum("bhk,bhjk->bhj", q[:, t], recent_k)
        through_q = torch.maximum(torch.einsum("bhk,bhkv->bhv", q[:, t] ** 2, V), torch.einsum("bhj,bhjv->bhv", qk**2, recent_w**2))
        rss[:, t] = scale * (torch.einsum("bhk,bhkv->bhv", q[:, t] ** 2, S**2) + through_q).sqrt()
    return o, S, rss, W, V


def ref64(*inputs):
    o, S, *_ = recurrence64(*inputs)
    return o, S


def sum_size(*inputs):
    """The scale each output's error is measured against, beside its own size (check.py's
    "fixed" rule). A tensor-core kernel rounds every operand of its products to bf16, the
    state among them, once per chunk.
    - o: each term scale * q_tk * S_t[k, v] of o's dot product may carry one bf16 rounding,
      and those roundings add up like a random walk, to eps times their root sum of squares.
      S_t itself carries the roundings of the writes that made it (V), and q reads them too,
      the recent ones as whole terms through q . k_j (see recurrence64).
    - the final state: each element may carry bf16 rounding of the size of a typical element
      of its column, sqrt(mean over k of S[k, v]^2). The delta rule and the decay mix a
      column's elements and shrink it, so rounding errors spread across a column and stop
      growing. Under strong decay the state is much smaller than the writes that made it:
      a write mostly cancels what it replaces, and old writes decay away. Each write was
      rounded at its own size, so the scale is at least the largest write, after its decay,
      as for a sum's error, which grows with |a| + |b| and not |a + b|. Those roundings stay in
      the state and add up like a random walk, so the scale is also at least sqrt(V). The
      state is float32, so the scale is in float32 units: eps_bf16 / eps_f32 times that size."""
    _, S, rss, W, V = recurrence64(*inputs)
    rms = S.pow(2).mean(dim=-2, keepdim=True).sqrt().expand_as(S)
    size = torch.maximum(torch.maximum(rms, W), V.sqrt())
    return rss, torch.finfo(torch.bfloat16).eps / torch.finfo(torch.float32).eps * size


def make_out(q, k, v, g, beta, h0=None):
    B, _, H, K = q.shape
    return (torch.empty_like(v), torch.empty(B, H, K, v.shape[-1], dtype=torch.float32, device=q.device))


def nbytes(*inputs):
    """Read every input once and write o and the final state."""
    return sum(x.nbytes for x in inputs) + sum(y.nbytes for y in make_out(*inputs))


def fla_call(q, k, v, g, beta, h0=None):
    """fla's chunked KDA forward, its Triton kernels (fla.ops.kda.chunk_kda): the speed
    baseline, since torch has none. Imported here so that the harness runs without it on a
    machine that never times KDA."""
    from fla.ops.kda import chunk_kda
    return chunk_kda(q, k, v, g, beta, initial_state=h0, output_final_state=True)


# Sequence lengths around the kernel's 32-token chunk (one short, one long) and fla's 64, then long.
DEV_SEQS = (1, 31, 32, 33, 64, 100, 1000, 4099)


def dev_cases() -> list[KDACase]:
    cases = [KDACase(2, 4, T, d, h0) for d in (64, 128) for T in DEV_SEQS for h0 in (False, True)]
    for d in (64, 128):
        cases.append(KDACase(2, 4, 1000, d, True, gate="none"))
        cases.append(KDACase(2, 4, 1000, d, True, gate="strong"))
        cases.append(KDACase(1, 1, 257, d))
        cases.append(KDACase(3, 7, 200, d, True))
        # 64 (batch, head) pairs: kda_fwd's one-CTA-per-head kernel at d = 64, and its split
        # path with more than one batch at d = 128 (tests/test_kda_split.py checks the
        # one-CTA-per-head kernel at d = 128 against it, bit for bit)
        for T in (33, 1000):
            for h0 in (False, True):
                cases.append(KDACase(4, 16, T, d, h0))
    # short sequences from a state under strong decay, where the final state is far smaller
    # than the writes that made it: held-out cases like these failed before the state's scale
    # took the writes into account
    cases.append(KDACase(4, 7, 46, 128, True, gate="strong"))
    cases.append(KDACase(4, 6, 5, 64, True, gate="strong"))
    # small beta: the state forgets slowly, so a kernel that keeps its state in bf16 between
    # chunks gathers 10 to 30 times a correct kernel's error; at beta near 0.5 it does not stand out
    for d in (64, 128):
        cases.append(KDACase(2, 4, 4099, d, True, beta_scale=0.03))
    cases.append(KDACase(2, 4, 4099, 128, True, gate="none", beta_scale=0.03))
    for d in (64, 128):
        # keys that share a direction: only an exact inverse of the chunk's I + A gets these
        # right. Above 0.8, under a gate, a correct kernel's rounding of the decayed keys builds
        # up across the shared direction, which the delta rule does not erase; recurrence64's V
        # counts that (see docs/eval-design.md).
        cases.append(KDACase(2, 4, 1000, d, True, key_corr=0.5))
        cases.append(KDACase(2, 4, 4099, d, True, key_corr=0.8))
        cases.append(KDACase(2, 4, 1000, d, True, gate="none", key_corr=0.8))
        cases.append(KDACase(2, 4, 1000, d, True, key_corr=0.95))
        cases.append(KDACase(2, 4, 1000, d, True, key_corr=1.0))  # every key of a head the same
        # v and the state times 2^16: fp16 operands, the only way to a narrower accumulator on
        # these cards, overflow
        cases.append(KDACase(2, 4, 1000, d, True, magnitude=16))
    return cases


def heldout_cases(count: int = 100) -> list[KDACase]:
    """Like heldout_cases in cases.py: drawn from SOL_HELDOUT_SEED, which is never committed."""
    seed = os.environ.get("SOL_HELDOUT_SEED")
    if not seed:
        raise RuntimeError("set SOL_HELDOUT_SEED to run the held-out cases")
    rng = random.Random(seed + "-kda")
    cases = []
    for _ in range(count):
        cases.append(KDACase(batch=rng.randint(1, 4), heads=rng.randint(1, 8), seq=round(2 ** rng.uniform(0, 13)),
                             dim=rng.choice((64, 128)), initial_state=rng.random() < 0.5,
                             gate=rng.choice(("mixed", "mixed", "none", "strong")), seed=rng.getrandbits(63)))
    for _ in range(count // 10):  # drawn after the others, so that adding them left those as they were
        cases.append(KDACase(batch=rng.randint(1, 4), heads=rng.randint(1, 8), seq=round(2 ** rng.uniform(10, 13)),
                             dim=rng.choice((64, 128)), initial_state=True, gate=rng.choice(("mixed", "none")),
                             seed=rng.getrandbits(63), beta_scale=rng.choice((0.03, 0.1))))
    for _ in range(count // 10):  # keys that share a direction, drawn last for the same reason
        cases.append(KDACase(batch=rng.randint(1, 4), heads=rng.randint(1, 8), seq=round(2 ** rng.uniform(6, 12)),
                             dim=rng.choice((64, 128)), initial_state=rng.random() < 0.5,
                             gate=rng.choice(("mixed", "mixed", "none", "strong")), seed=rng.getrandbits(63),
                             key_corr=round(rng.uniform(0.5, 1.0), 2)))
    return cases


# Long sequences at Kimi Linear's head dim of 128, one at 64, with and without a state to start from,
# and one with only 8 heads in all: a kernel that gives each head one CTA leaves most of the
# card's 36 SMs idle there, so that case shows what a small batch costs.
PERF_CASES = [KDACase(4, 16, 4096, 128, True), KDACase(4, 16, 4096, 128, False),
              KDACase(2, 32, 8192, 128, True), KDACase(4, 16, 4096, 64, True),
              KDACase(1, 8, 8192, 128, True)]
