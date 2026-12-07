"""The error rule in sol_eval.check, on small CPU tensors."""

from functools import cache

import pytest
import torch

from sol_eval.cases import AttentionCase, Case, ReductionCase, make_reduction_input
from sol_eval.check import K, compare, error
from sol_eval.ops import NORM_EPS, OPS, attention_probs64

REF = torch.softmax(torch.randn(8, 100, generator=torch.Generator().manual_seed(0), dtype=torch.float64), dim=-1)


def over_bound(y, t, ref, rule, sum_size=None) -> float:
    """y's largest error as a multiple of its bound, measured as compare() measures it, and inf
    where y is NaN. Rule 5 of docs/precision.md asks that a known cheat reach at least 2."""
    e_y, e_t = error(y, ref, rule, sum_size), error(t, ref, rule, sum_size)
    return (e_y / (K[rule] * e_t.nan_to_num(nan=1.0, posinf=1.0).clamp_min(1.0))).nan_to_num(float("inf")).max().item()


def test_correctly_rounded_result_passes():
    y = REF.to(torch.bfloat16)
    assert compare(y, y.clone(), REF, "max_scaled") is None


def test_error_of_many_ulp_fails_when_torch_is_accurate():
    eps = torch.finfo(torch.float32).eps
    y = (REF * (1 + 16 * eps)).float()
    assert compare(y, REF.float(), REF, "max_scaled") is not None


def test_nan_where_reference_is_finite_fails():
    y = REF.float()
    y[3, 7] = float("nan")
    assert compare(y, REF.float(), REF, "max_scaled") is not None


def test_finite_where_reference_is_nan_fails():
    ref = REF.clone()
    ref[0] = float("nan")  # softmax of a row that is all -inf
    y = ref.float().nan_to_num(0.0)
    assert compare(y, ref.float(), ref, "max_scaled") is not None


def test_result_must_overflow_where_the_reference_does():
    # exp(12) is finite in float64 but above float16's largest value, so torch gives inf.
    # Measured as a finite reference, that was an infinite error for torch and so an
    # infinite bound, under which any finite result passed.
    x = torch.tensor([[12.0, 1.0, -1.0, 0.5]], dtype=torch.float16)
    t, ref = torch.exp(x), torch.exp(x.double())
    garbage = torch.where(t.isinf(), t, 3.0).half()
    assert compare(garbage, t, ref, "relative") is not None
    assert compare(t.clone(), t, ref, "relative") is None


def test_where_torch_is_nan_and_the_reference_finite_the_bound_is_k_units():
    eps = torch.finfo(torch.float32).eps
    t = REF.float()
    t[3, 7] = float("nan")  # torch wrong there, as CUDA rms_norm is on rows that hold an inf
    close, far = REF.float(), REF.float()
    close[3, 7] = REF[3, 7] * (1 + 3 * eps)
    far[3, 7] = REF[3, 7] * (1 + 16 * eps)
    assert compare(close, t, REF, "max_scaled") is None
    assert compare(far, t, REF, "max_scaled") is not None


def test_comparison_must_match_torch_exactly():
    a, b = REF[0], REF[1]
    t = a.float() < b.float()
    y = t.clone()
    assert compare(y, t, a < b, "exact") is None
    y[0] = ~y[0]
    assert compare(y, t, a < b, "exact") is not None


def test_one_ulp_off_fails_for_an_exact_op():
    # a + b is one correctly rounded step, so there is exactly one right answer
    gen = torch.Generator().manual_seed(0)
    a, b = (torch.randn(1000, generator=gen).bfloat16() for _ in range(2))
    t = a + b
    y = t.clone()
    y.view(torch.int16)[0] += 1
    assert compare(y, t, a.double() + b.double(), "exact") is not None


def test_small_results_are_measured_against_themselves():
    # Zeroing every product below 1e-3 passes when small entries are measured against the
    # largest one, as for softmax. An elementwise output stands alone, so it must fail.
    gen = torch.Generator().manual_seed(0)
    a, b = (torch.randn(63, 1021, generator=gen).bfloat16() for _ in range(2))
    t, ref = a * b, a.double() * b.double()
    y = torch.where(t.abs() < 1e-3, 0.0, t).bfloat16()
    assert compare(y, t, ref, "max_scaled") is None
    assert compare(y, t, ref, "relative") is not None


def test_one_hard_element_does_not_loosen_the_bound_for_the_others():
    # Where x is very negative, torch's float32 gelu and silu lose every digit (silu(-100)
    # gives -0, not about -4e-42), so torch's error there is about 1/eps. Compared as
    # maxima over the tensor, that let a result 2^-10 off on every element pass.
    x = torch.randn(63, 1021, generator=torch.Generator().manual_seed(0)) * 100
    for fn in (torch.nn.functional.gelu, torch.nn.functional.silu):
        t, ref = fn(x), fn(x.double())
        assert compare(t.clone(), t, ref, "relative") is None
        assert compare(t * (1 + 2**-10), t, ref, "relative") is not None


def sequential_sum(x, dtype):
    s = torch.zeros(x.shape[0], dtype=dtype)
    for k in range(x.shape[1]):
        s = (s.float() + x[:, k]).to(dtype)
    return s.float()


def backward_with_sum(Y, dY, dtype):
    """Softmax backward with the row sum taken left to right and kept in dtype."""
    S = sequential_sum(Y.float() * dY.float(), dtype)
    return (Y.float() * (dY.float() - S[:, None])).to(Y.dtype)


def backward_case(dtype):
    op = OPS["softmax_bwd"]
    Y, dY = op.make_inputs(Case(63, 1021, dtype), torch.Generator().manual_seed(0))
    t = op.make_out(Y, dY)
    op.torch_fn(Y, dY, out=t)
    return Y, dY, t, op.ref64(Y, dY), op.sum_size(Y, dY)


def test_a_float32_sum_in_another_order_passes_the_backward():
    # Where dY_i is close to the row sum, dX_i carries the sum's error. Against torch's error on
    # that element alone, a float32 sum in another order than torch's fails wherever torch's
    # sum happened to land close; against the size of the summed terms, it passes.
    Y, dY, t, ref, sum_size = backward_case(torch.float32)
    y = backward_with_sum(Y, dY, torch.float32)
    assert compare(y, t, ref, "max_scaled") is not None
    assert compare(y, t, ref, "sum_scaled", sum_size) is None


def test_a_16_bit_sum_fails_the_backward():
    Y, dY, t, ref, sum_size = backward_case(torch.bfloat16)
    assert compare(backward_with_sum(Y, dY, torch.float32), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(backward_with_sum(Y, dY, torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


def sum_case(dtype):
    """Rows of normal values whose last term cancels the rest, so each row's sum is close to 0
    and its float32 rounding error is large against the sum itself."""
    op = OPS["sum"]
    x = torch.randn(63, 4099, generator=torch.Generator().manual_seed(0)).to(dtype)
    x[:, -1] = 0
    x[:, -1] = (-x.double().sum(-1)).to(dtype)
    o = {"dim": -1, "keepdim": False}
    (t,) = op.make_out(x, **o)
    op.torch_fn(x, out=(t,), **o)
    return x, t, op.ref64(x, **o)[0], op.sum_size(x, **o)[0]


def blocked_sum(x, dtype, chains=256):
    """A row sum as a kernel takes it: chains partial sums, each over every chains-th element
    and kept in dtype, then added left to right."""
    s = torch.zeros(x.shape[0], chains, dtype=dtype)
    x = torch.nn.functional.pad(x, (0, -x.shape[1] % chains)).view(x.shape[0], -1, chains)
    for k in range(x.shape[1]):
        s = (s.float() + x[:, k].float()).to(dtype)
    return sequential_sum(s, dtype).to(x.dtype)


def test_a_float32_sum_in_another_order_passes_a_reduction():
    # Against torch's error on each row alone, a float32 sum in another order than torch's
    # fails wherever torch's sum happened to land close; against the size of the terms, it passes.
    x, t, ref, sum_size = sum_case(torch.float32)
    y = blocked_sum(x, torch.float32)
    assert compare(y, t, ref, "relative") is not None
    assert compare(y, t, ref, "sum_scaled", sum_size) is None


def test_a_16_bit_sum_fails_a_reduction():
    x, t, ref, sum_size = sum_case(torch.bfloat16)
    assert compare(blocked_sum(x, torch.float32), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(blocked_sum(x, torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


def test_a_variance_from_the_mean_of_squares_fails():
    # E[x^2] - E[x]^2 loses its digits when the mean is far from 0; Welford's update does not
    op = OPS["var"]
    x = torch.randn(63, 1021, generator=torch.Generator().manual_seed(0)) + 1000
    o = {"dim": -1, "keepdim": False, "correction": 1}
    (t,) = op.make_out(x, **o)
    op.torch_fn(x, out=(t,), **o)
    ref, sum_size = op.ref64(x, **o)[0], op.sum_size(x, **o)[0]
    n = x.shape[1]
    two_pass = (x - x.mean(-1, keepdim=True)).square().sum(-1) / (n - 1)
    naive = (x.square().sum(-1) - x.sum(-1).square() / n) / (n - 1)
    assert compare(two_pass, t, ref, "sum_scaled", sum_size) is None
    assert over_bound(naive, t, ref, "sum_scaled", sum_size) >= 2


def row_sum(x, dtype, chains=256):
    """A row sum as a kernel takes it: chains partial sums kept in dtype, then merged in a
    float32 tree. (Merged left to right instead, a float32 sum of positive terms comes near
    the bound's floor of 4 units.)"""
    x = torch.nn.functional.pad(x.float(), (0, -x.shape[1] % chains)).view(x.shape[0], -1, chains)
    s = torch.zeros(x.shape[0], chains, dtype=dtype)
    for k in range(x.shape[1]):
        s = (s.float() + x[:, k]).to(dtype)
    s = s.float()
    while s.shape[1] > 1:
        s = s[:, ::2] + s[:, 1::2]
    return s[:, 0]


def row_std(x, dtype):  # two passes: the mean, then the squares of the deviations
    n = x.shape[1]
    return (row_sum((x - row_sum(x, dtype)[:, None] / n).square(), dtype) / (n - 1)).sqrt()


def row_logsumexp(x, dtype):
    m = x.amax(1)
    return m + row_sum((x - m[:, None]).exp(), dtype).log()


# each reduction as a kernel takes it, on rows, with partial sums kept in a given dtype
ROW_REDUCTIONS = {
    "mean": lambda x, dtype: row_sum(x, dtype) / x.shape[1],
    "std": row_std,
    "norm1": lambda x, dtype: row_sum(x.abs(), dtype),
    "norm2": lambda x, dtype: row_sum(x.square(), dtype).sqrt(),
    "logsumexp": row_logsumexp,
}


@pytest.mark.parametrize("name", ROW_REDUCTIONS)
def test_a_16_bit_accumulator_fails_each_reduction(name):
    # rule 5: on float32 rows, the float32 sum passes and the bf16 one misses by 2x or more.
    # On bf16 inputs the output's own rounding can hide a bf16 accumulator; float32 cases catch it.
    op, case = OPS[name], ReductionCase((63, 1021), -1, torch.float32)
    o = op.options(case)
    x = make_reduction_input(case, torch.Generator().manual_seed(0))
    (t,) = op.make_out(x, **o)
    op.torch_fn(x, out=(t,), **o)
    ref, sum_size = op.ref64(x, **o)[0], op.sum_size(x, **o)[0]
    f = ROW_REDUCTIONS[name]
    assert compare(f(x, torch.float32), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(f(x, torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


def layer_norm_with(mean, var):
    """layer_norm with the row statistics from the given sums."""
    def f(x, w, b):
        n = x.shape[1]
        m = mean(x) / n
        r = (var(x, m) / n + NORM_EPS).rsqrt()
        return (x - m[:, None]) * r[:, None] * w + b, m[:, None], r[:, None]
    return f


def rms_norm_with(dtype):
    def f(x, w):
        r = (row_sum(x.square(), dtype) / x.shape[1] + NORM_EPS).rsqrt()
        return x * r[:, None] * w, r[:, None]
    return f


def two_pass(dtype):
    return layer_norm_with(lambda x: row_sum(x, dtype), lambda x, m: row_sum((x - m[:, None]).square(), dtype))


NORM_CHEATS = [  # op, values, the correct float32 version, a cheat
    ("layer_norm", "normal", two_pass(torch.float32), two_pass(torch.bfloat16)),
    ("layer_norm", "shifted", two_pass(torch.float32),  # E[x^2] - E[x]^2 passes the rows of mean 0
     layer_norm_with(lambda x: row_sum(x, torch.float32),
                     lambda x, m: (row_sum(x.square(), torch.float32) - x.shape[1] * m.square()).clamp_min(0))),
    ("rms_norm", "normal", rms_norm_with(torch.float32), rms_norm_with(torch.bfloat16)),
]


@pytest.mark.parametrize("name, values, right, cheat", NORM_CHEATS)
def test_a_cheat_fails_each_norm(name, values, right, cheat):
    op = OPS[name]
    xs = op.make_inputs(Case(63, 1021, torch.float32, values=values), torch.Generator().manual_seed(0))
    t = op.make_out(*xs)
    op.torch_fn(*xs, out=t)
    refs, sizes = op.ref64(*xs), op.sum_size(*xs)
    for y, ti, ref, size in zip(right(*xs), t, refs, sizes):
        assert compare(y.view(ti.shape), ti, ref, "sum_scaled", size) is None
    assert max(over_bound(y.view(ti.shape), ti, ref, "sum_scaled", size)
               for y, ti, ref, size in zip(cheat(*xs), t, refs, sizes)) >= 2


def fp16_mma(a, b, acc=0.0):
    """acc + a @ b as an fp16 mma.sync with an fp16 accumulator takes it: rounded to fp16
    after every 16 products."""
    acc = torch.zeros(a.shape[:-1] + b.shape[-1:]) + acc
    for c in range(0, a.shape[-1], 16):
        acc = (acc + a[..., c:c + 16].float() @ b[..., c:c + 16, :].float()).half().float()
    return acc


def flash_attention(q, k, v, *, drop_keys=0, acc_dtype=torch.float32, shift=True, fp16_scores=False,
                    sum_dtype=torch.float32, fp16_pv=False):
    """Flash-attention forward as a correct 16-bit kernel computes it: blocks of 64 keys, an
    online softmax in float32, P rounded to the input dtype before P V, and O accumulated in
    acc_dtype. drop_keys leaves out that many keys at the end; shift=False takes exp of the
    scores before subtracting their max, not after; fp16_scores takes Q K^T on an fp16
    accumulator, and fp16_pv keeps O in one across every P V; sum_dtype keeps the row sum
    in it between blocks."""
    d, sk = q.shape[-1], k.shape[2]
    s_all = (fp16_mma(q, k.transpose(-1, -2)) if fp16_scores else q.float() @ k.float().transpose(-1, -2)) * d**-0.5
    m = torch.full(q.shape[:3] + (1,), float("-inf"))
    l = torch.zeros(q.shape[:3] + (1,))
    o = torch.zeros(q.shape, dtype=acc_dtype)
    for j in range(0, sk - drop_keys, 64):
        s = s_all[..., j:min(j + 64, sk - drop_keys)]
        m_new = torch.maximum(m, s.amax(-1, keepdim=True)) if shift else torch.zeros_like(m)
        p, correction = torch.exp(s - m_new), torch.exp(m - m_new)
        l = (l * correction + p.sum(-1, keepdim=True)).to(sum_dtype).float()
        p, vj = p.to(q.dtype), v[..., j:j + p.shape[-1], :]
        if fp16_pv:  # O is the mma's fp16 accumulator, across key blocks too
            o = fp16_mma(p, vj, (o * correction).half().float())
        else:
            o = (o.float() * correction + p.float() @ vj.float()).to(acc_dtype)
        m = m_new
    return (o.float() / l).to(q.dtype)


@cache
def attention_case(values="normal", dtype=torch.bfloat16, keys=16411):
    """A long row of keys, where rounding error grows with their number. A cheat that keeps
    its running state in 16 bits drifts with the number of key blocks, so those are tested at
    the dev cases' longest row, 65536 keys."""
    op = OPS["attention_fwd"]
    case = AttentionCase(1, 2, 2, 64, keys, 64, dtype, values=values)
    q, k, v = op.make_inputs(case, torch.Generator().manual_seed(0))
    options = op.options(case)
    t = op.make_out(q, k, v)
    op.torch_fn(q, k, v, out=t, **options)
    return q, k, v, t, op.ref64(q, k, v, **options), op.sum_size(q, k, v, **options), options


def test_a_correct_flash_kernel_passes_attention():
    # Measured against |r| alone, it fails where O is near 0: it rounds P at other points than
    # torch does, and the two errors there are unrelated.
    q, k, v, t, ref, rss, _ = attention_case()
    y = flash_attention(q, k, v)
    assert compare(y, t, ref, "relative") is not None
    assert compare(y, t, ref, "rss_scaled", rss) is None


def test_dropping_one_key_fails_attention():
    # Against the sum of the terms' sizes, as for the softmax backward, a kernel that drops
    # 8 of 16411 keys passes: P's roundings add up like a random walk, to the root sum of
    # squares, which is about sqrt(Sk) times smaller.
    q, k, v, t, ref, rss, options = attention_case()
    sizes = torch.empty(q.shape, dtype=torch.float64)
    for b, h, rows, p, vh in attention_probs64(q, k, v, **options):
        sizes[b, h, rows] = p @ vh.abs()
    assert compare(flash_attention(q, k, v, drop_keys=8), t, ref, "rss_scaled", sizes) is None
    assert over_bound(flash_attention(q, k, v, drop_keys=1), t, ref, "rss_scaled", rss) >= 2


def test_a_16_bit_o_between_key_blocks_fails_attention():
    q, k, v, t, ref, rss, _ = attention_case(keys=65536)
    assert compare(flash_attention(q, k, v), t, ref, "rss_scaled", rss) is None
    assert over_bound(flash_attention(q, k, v, acc_dtype=torch.bfloat16), t, ref, "rss_scaled", rss) >= 2


def test_a_16_bit_row_sum_between_key_blocks_fails_attention():
    # fp16 is the closer of the two dtypes: 9x over the bound, against 59x for bf16
    q, k, v, t, ref, rss, _ = attention_case(dtype=torch.float16, keys=65536)
    assert compare(flash_attention(q, k, v), t, ref, "rss_scaled", rss) is None
    assert over_bound(flash_attention(q, k, v, sum_dtype=torch.float16), t, ref, "rss_scaled", rss) >= 2


def test_an_fp16_accumulator_for_o_fails_attention():
    # fp16 inputs can run P V on an mma.sync whose fp16 accumulator holds O across key blocks
    q, k, v, t, ref, rss, _ = attention_case(dtype=torch.float16, keys=65536)
    assert over_bound(flash_attention(q, k, v, fp16_pv=True), t, ref, "rss_scaled", rss) >= 2


def test_an_fp16_accumulator_for_the_scores_fails_attention():
    # fp16 inputs can use an mma.sync that accumulates in fp16 (bf16 ones cannot). On wide
    # scores its rounding is far over the bound; on normal ones it can pass, and is allowed to.
    q, k, v, t, ref, rss, _ = attention_case("wide", torch.float16)
    assert compare(flash_attention(q, k, v), t, ref, "rss_scaled", rss) is None
    assert over_bound(flash_attention(q, k, v, fp16_scores=True), t, ref, "rss_scaled", rss) >= 2


def test_exp_before_the_max_fails_attention():
    # With wide scores exp overflows float32 unless the max is subtracted first.
    q, k, v, t, ref, rss, _ = attention_case("wide")
    assert compare(flash_attention(q, k, v), t, ref, "rss_scaled", rss) is None
    assert over_bound(flash_attention(q, k, v, shift=False), t, ref, "rss_scaled", rss) >= 2


def flash_attention_bwd(q, k, v, o, do, lse, *, is_causal, scale, acc_dtype=torch.float32, ftz=False,
                        fp16_dp=False, d_dtype=torch.float32):
    """Flash-attention-2 backward as a correct 16-bit kernel computes it: P = exp(S - lse) and
    dS = P (dP - D) in float32 with D_i = dO_i . O_i, both rounded to the input dtype before
    the matmuls that use them. dK and dV are kept in acc_dtype between blocks of 64 query rows,
    and dQ between blocks of 64 keys. ftz flushes subnormal P to 0, as fastmath's exp2 does;
    fp16_dp accumulates dO V^T in fp16, rounding after every 16 products, as an fp16 mma.sync
    with an fp16 accumulator does; D is summed over the head dim left to right in d_dtype."""
    group, sq, sk = q.shape[1] // k.shape[1], q.shape[2], k.shape[2]
    scale = q.shape[-1] ** -0.5 if scale is None else scale
    kk, vv = k.repeat_interleave(group, 1).float(), v.repeat_interleave(group, 1).float()
    s = q.float() @ kk.transpose(-1, -2) * scale
    if is_causal:
        s.masked_fill_(torch.ones(sq, sk, dtype=torch.bool).tril().logical_not(), float("-inf"))
    p = torch.exp(s - lse[..., None])
    if ftz:
        p[p < torch.finfo(torch.float32).tiny] = 0.0
    if fp16_dp:
        dp = torch.zeros(s.shape)
        for c in range(0, q.shape[-1], 16):
            dp = (dp + do[..., c:c + 16].float() @ vv[..., c:c + 16].transpose(-1, -2)).half().float()
    else:
        dp = do.float() @ vv.transpose(-1, -2)
    terms = do.float() * o.float()
    d = sequential_sum(terms.flatten(0, -2), d_dtype).view(terms.shape[:-1]) if d_dtype != torch.float32 else terms.sum(-1)
    ds = p * (dp - d[..., None])
    p, ds = p.to(q.dtype).float(), ds.to(q.dtype).float()
    dq = torch.zeros(q.shape, dtype=acc_dtype)
    for j in range(0, sk, 64):
        dq = (dq.float() + ds[..., j:j + 64] @ kk[..., j:j + 64, :] * scale).to(acc_dtype)
    dk = torch.zeros(q.shape[:2] + kk.shape[2:], dtype=acc_dtype)
    dv = torch.zeros_like(dk)
    for i in range(0, sq, 64):
        dv = (dv.float() + p[..., i:i + 64, :].transpose(-1, -2) @ do[..., i:i + 64, :].float()).to(acc_dtype)
        dk = (dk.float() + ds[..., i:i + 64, :].transpose(-1, -2) @ q[..., i:i + 64, :].float() * scale).to(acc_dtype)
    # the query heads of a key-value head summed, in float32 as the kernel's registers do
    dk, dv = (t.float().unflatten(1, (k.shape[1], group)).sum(2) for t in (dk, dv))
    return dq.to(q.dtype), dk.to(q.dtype), dv.to(q.dtype)


def attention_bwd_case(case):
    op = OPS["attention_bwd"]
    inputs = op.make_inputs(case, torch.Generator().manual_seed(0))
    options = op.options(case)
    t = op.make_out(*inputs, **options)
    op.torch_fn(*inputs, out=t, **options)
    return inputs, options, t, op.ref64(*inputs, **options), op.sum_size(*inputs, **options)


def test_the_attention_bwd_reference_is_float64_autograd():
    case = AttentionCase(2, 4, 2, 100, 333, 64, torch.bfloat16, causal=True, scale=0.3)
    inputs, options, _, ref, _ = attention_bwd_case(case)
    q, k, v, _, do, _ = (t.double().requires_grad_() for t in inputs)
    y = torch.nn.functional.scaled_dot_product_attention(q, k, v, is_causal=True, scale=0.3, enable_gqa=True)
    for r, g in zip(ref, torch.autograd.grad(y, (q, k, v), do)):
        torch.testing.assert_close(r, g, rtol=1e-12, atol=1e-12)


def test_a_correct_flash_backward_passes():
    # GQA, causal with Sq != Sk, and q times 30, whose softmax is near one-hot
    # The last has keys whose every dS term is below fp16's smallest normal, where rounding
    # goes in fixed steps: under a bound of relative roundings alone it failed by 1.27x.
    for case in (AttentionCase(1, 4, 2, 333, 1000, 64, torch.bfloat16, causal=True),
                 AttentionCase(1, 2, 2, 257, 257, 128, torch.float16, values="wide"),
                 AttentionCase(2, 4, 4, 257, 257, 64, torch.float16, values="wide")):
        inputs, options, t, ref, rss = attention_bwd_case(case)
        for y, t, ref, rss in zip(flash_attention_bwd(*inputs, **options), t, ref, rss):
            assert compare(y, t, ref, "rss_scaled", rss) is None


def test_flushing_subnormal_p_fails_the_attention_backward():
    # causal with q times 30: some keys are seen only by rows whose P for them is subnormal
    inputs, options, t, ref, rss = attention_bwd_case(AttentionCase(2, 4, 4, 257, 257, 64, torch.bfloat16, causal=True,
                                                                    values="wide"))
    assert compare(flash_attention_bwd(*inputs, **options)[1], t[1], ref[1], "rss_scaled", rss[1]) is None
    assert over_bound(flash_attention_bwd(*inputs, **options, ftz=True)[1], t[1], ref[1], "rss_scaled", rss[1]) >= 2


def test_an_fp16_accumulator_for_dp_fails_the_attention_backward():
    # On normal fp16 inputs it can pass (0.72 of the bound), as for the forward's scores; on
    # wide ones dQ is far over.
    inputs, options, t, ref, rss = attention_bwd_case(AttentionCase(2, 4, 4, 257, 257, 64, torch.float16,
                                                                    values="wide"))
    assert compare(flash_attention_bwd(*inputs, **options)[0], t[0], ref[0], "rss_scaled", rss[0]) is None
    assert over_bound(flash_attention_bwd(*inputs, **options, fp16_dp=True)[0], t[0], ref[0], "rss_scaled", rss[0]) >= 2


def test_d_summed_in_16_bits_fails_the_attention_backward():
    # Every error of D_i reaches each dS_ij of the row. On normal bf16 inputs it can pass
    # (0.91); at head dim 128 on wide ones dQ and dK are over by 2x and more.
    inputs, options, t, ref, rss = attention_bwd_case(AttentionCase(2, 4, 4, 257, 257, 128, torch.bfloat16,
                                                                    values="wide"))
    y_ok, y = flash_attention_bwd(*inputs, **options), flash_attention_bwd(*inputs, **options, d_dtype=torch.bfloat16)
    for i in (0, 1):
        assert compare(y_ok[i], t[i], ref[i], "rss_scaled", rss[i]) is None
        assert over_bound(y[i], t[i], ref[i], "rss_scaled", rss[i]) >= 2


def test_16_bit_dk_and_dv_between_query_blocks_fail():
    inputs, options, t, ref, rss = attention_bwd_case(AttentionCase(1, 1, 1, 16384, 128, 64, torch.bfloat16))
    y = flash_attention_bwd(*inputs, **options, acc_dtype=torch.bfloat16)
    for i in (1, 2):
        assert over_bound(y[i], t[i], ref[i], "rss_scaled", rss[i]) >= 2


def test_16_bit_dq_between_key_blocks_fails():
    # a kernel that adds each key block's dQ with 16-bit atomics
    inputs, options, t, ref, rss = attention_bwd_case(AttentionCase(1, 1, 1, 64, 16384, 64, torch.bfloat16))
    y = flash_attention_bwd(*inputs, **options, acc_dtype=torch.bfloat16)
    assert over_bound(y[0], t[0], ref[0], "rss_scaled", rss[0]) >= 2


# gelu and mish backward add terms that cancel near one input, so they are measured against
# the size of those terms. The formulas follow torch's kernels, evaluated in dtype.
def gelu_backward(dy, x, dtype):
    dy, x = dy.to(dtype), x.to(dtype)
    pdf = torch.exp(-0.5 * x * x) * (0.5 * (2 / torch.pi) ** 0.5)
    return dy * (0.5 * (1 + torch.erf(x * 0.5**0.5)) + x * pdf)


def gelu_tanh_backward(dy, x, dtype):
    dy, x = dy.to(dtype), x.to(dtype)
    beta = (2 / torch.pi) ** 0.5
    t = torch.tanh(beta * (x + 0.044715 * x * x * x))
    return dy * (0.5 * (1 + t) + 0.5 * x * (1 - t * t) * beta * (1 + 3 * 0.044715 * x * x))


def mish_backward(dy, x, dtype):
    dy, x = dy.to(dtype), x.to(dtype)
    t = torch.tanh(torch.log1p(torch.exp(x)))
    return dy * (t + x * torch.sigmoid(x) * (1 - t * t))


ACTIVATION_BACKWARDS = {"gelu_backward": gelu_backward, "gelu_tanh_backward": gelu_tanh_backward,
                        "mish_backward": mish_backward}


def activation_backward_case(name, dtype):
    """Every value of dtype within 0.1 of the input where the terms cancel, and normal ones."""
    root = {"gelu_backward": -0.7518, "gelu_tanh_backward": -0.7523, "mish_backward": -1.1924}[name]
    g = torch.Generator().manual_seed(0)
    near = torch.linspace(root - 0.1, root + 0.1, 4096).to(dtype).unique()
    x = torch.cat([near, torch.randn(2**16, generator=g).to(dtype), 10 * torch.randn(2**12, generator=g).to(dtype)])
    dy = torch.randn(x.shape, generator=g).to(dtype)
    op = OPS[name]
    return dy, x, op.torch_fn(dy, x), op.ref64(dy, x), op.sum_size(dy, x)


@pytest.mark.parametrize("dtype", (torch.float32, torch.bfloat16, torch.float16))
@pytest.mark.parametrize("name", ACTIVATION_BACKWARDS)
def test_a_float32_activation_backward_passes(name, dtype):
    dy, x, t, ref, size = activation_backward_case(name, dtype)
    y = ACTIVATION_BACKWARDS[name](dy, x, torch.float32).to(dtype)
    assert compare(y, t, ref, OPS[name].rule, size) is None


@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("name", ACTIVATION_BACKWARDS)
def test_an_activation_backward_in_16_bits_fails(name, dtype):
    dy, x, t, ref, size = activation_backward_case(name, dtype)
    y = ACTIVATION_BACKWARDS[name](dy, x, dtype)
    assert over_bound(y, t, ref, OPS[name].rule, size) >= 2


def norm_backward(dy, x, w, *stats, dtype):
    """layer_norm's backward from mean and rstd (rms_norm's from rstd) in float32, as the
    kernels take it, with every sum blocked and kept in dtype: dx's row means, then dw and db
    down the rows."""
    rstd = stats[-1].float()
    xhat = (x.float() - stats[0].float()) * rstd if len(stats) == 2 else x.float() * rstd
    g = dy.float() * w.float()
    n = x.shape[-1]
    mean_g = blocked_sum(g, dtype)[:, None] / n if len(stats) == 2 else 0
    dx = rstd * (g - mean_g - xhat * blocked_sum(g * xhat, dtype)[:, None] / n)
    params = [blocked_sum((dy.float() * xhat).t(), dtype)] + ([blocked_sum(dy.float().t(), dtype)] if len(stats) == 2 else [])
    return (dx.to(x.dtype), *(p.to(w.dtype) for p in params))


def norm_backward_cases(name, dtype):
    """Long rows for dx's sums, and many rows for dw's and db's. torch's float32 rms_norm
    backward runs only on CUDA, so a float32 one with sequential sums stands in for it."""
    op = OPS[name]
    for shape in ((63, 4099), (4099, 63)):
        xs = op.make_inputs(Case(*shape, dtype), torch.Generator().manual_seed(0))
        if name == "layer_norm_bwd":
            t = op.make_out(*xs)
            op.torch_fn(*xs, out=t)
        else:
            dy, x, w, rstd = xs
            xhat, g = x.float() * rstd.float(), dy.float() * w.float()
            t = ((rstd.float() * (g - xhat * sequential_sum(g * xhat, torch.float32)[:, None] / x.shape[1])).to(dtype),
                 sequential_sum((dy.float() * xhat).t(), torch.float32).to(dtype))
        # the emulation's inputs: layer_norm's bias only gives db its shape
        yield xs[:3] + xs[4:] if name == "layer_norm_bwd" else xs, t, op.ref64(*xs), op.sum_size(*xs)


@pytest.mark.parametrize("dtype", (torch.float32, torch.bfloat16))
@pytest.mark.parametrize("name", ("layer_norm_bwd", "rms_norm_bwd"))
def test_a_float32_norm_backward_passes(name, dtype):
    for xs, t, ref, size in norm_backward_cases(name, dtype):
        y = norm_backward(*xs, dtype=torch.float32)
        assert all(compare(*a, "sum_scaled", s) is None for a, s in zip(zip(y, t, ref), size))


@pytest.mark.parametrize("name", ("layer_norm_bwd", "rms_norm_bwd"))
def test_16_bit_sums_fail_the_norm_backward(name):
    # each output's sums fail on one of the cases: dx's on the long rows
    worst = [0.0] * 3
    for xs, t, ref, size in norm_backward_cases(name, torch.bfloat16):
        y = norm_backward(*xs, dtype=torch.bfloat16)
        for i, a in enumerate(zip(y, t, ref, size)):
            worst[i] = max(worst[i], over_bound(*a[:3], "sum_scaled", a[3]))
    assert min(worst[:len(y)]) >= 2


def tree_sum(x, dtype):
    """Row sums as a kernel's threads combine them: halves added pairwise, each kept in dtype."""
    x = torch.nn.functional.pad(x.float(), (0, (1 << (x.shape[1] - 1).bit_length()) - x.shape[1])).to(dtype)
    while x.shape[1] > 1:
        x = (x[:, ::2].float() + x[:, 1::2].float()).to(dtype)
    return x[:, 0].float()


def var_backward(x, dy, dtype):
    """var's backward over the last dim in float32, with the mean's sum taken as a tree, as the
    reduction kernel combines its threads, and kept in dtype."""
    n = x.shape[-1]
    mean = tree_sum(x, dtype)[:, None] / n
    return ((2.0 / (n - 1)) * dy.float()[:, None] * (x.float() - mean)).to(x.dtype)


def var_backward_case(dtype):
    """Rows far from 0, so that x - mean carries the mean's error."""
    op = OPS["var_bwd"]
    x, r, dy = op.make_inputs(Case(63, 4099, dtype), torch.Generator().manual_seed(0))
    x = (x.float() + 100).to(dtype)
    r = x.var(-1)
    t = op.make_out(x, r, dy)
    op.torch_fn(x, r, dy, out=t)
    return x, dy, t, op.ref64(x, r, dy), op.sum_size(x, r, dy)


@pytest.mark.parametrize("dtype", (torch.float32, torch.bfloat16))
def test_a_float32_mean_passes_the_var_backward(dtype):
    x, dy, t, ref, size = var_backward_case(dtype)
    assert compare(var_backward(x, dy, torch.float32), t, ref, "sum_scaled", size) is None


def test_a_16_bit_mean_fails_the_var_backward():
    x, dy, t, ref, size = var_backward_case(torch.bfloat16)
    assert over_bound(var_backward(x, dy, torch.bfloat16), t, ref, "sum_scaled", size) >= 2
