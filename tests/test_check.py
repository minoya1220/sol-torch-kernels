"""The error rule in sol_eval.check, on small CPU tensors."""

import pytest
import torch

from sol_eval.cases import Case, ReductionCase, make_reduction_input
from sol_eval.check import K, compare, error
from sol_eval.ops import NORM_EPS, OPS

REF = torch.softmax(torch.randn(8, 100, generator=torch.Generator().manual_seed(0), dtype=torch.float64), dim=-1)


def over_bound(y, t, ref, rule, sum_size=None) -> float:
    """y's largest error as a multiple of its bound, measured as compare() measures it. Rule 5
    of docs/precision.md asks that a known cheat reach at least 2."""
    e_y, e_t = error(y, ref, rule, sum_size), error(t, ref, rule, sum_size)
    return (e_y / (K[rule] * e_t.nan_to_num(nan=1.0, posinf=1.0).clamp_min(1.0))).max().item()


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


def scan_case(name, values, dtype, n=4099, rows=63):
    """Rows of a scan op's own inputs, torch's result, the reference and the sum sizes."""
    op = OPS[name]
    (x,) = op.make_inputs(ReductionCase((rows, n), -1, dtype, values=values), torch.Generator().manual_seed(0))
    o = {"dim": -1}
    t = op.make_out(x, **o)
    op.torch_fn(x, out=t, **o)
    return x, t, op.ref64(x, **o), op.sum_size(x, **o)


def scan_in(x, step, dtype, chains=1):
    """An inclusive scan along the last dim with the running state kept in dtype. With chains > 1,
    the row is cut into `chains` stretches, each scanned from the identity, and each stretch's
    result then combined with the total of the stretches before it, as a multi-block kernel does."""
    x = x.float()
    out = torch.empty_like(x)
    cut = -(-x.shape[1] // chains)
    carry = None
    for start in range(0, x.shape[1], cut):
        s = None
        for k in range(start, min(start + cut, x.shape[1])):
            s = x[:, k].to(dtype).float() if s is None else step(s, x[:, k]).to(dtype).float()
            out[:, k] = s if carry is None else step(carry, s).to(dtype).float()
        carry = out[:, min(start + cut, x.shape[1]) - 1]
    return out


def test_a_float32_cumsum_in_another_order_passes_and_a_16_bit_one_fails():
    for dtype in (torch.bfloat16, torch.float32):
        x, t, ref, sum_size = scan_case("cumsum", "normal", dtype)
        y = scan_in(x, torch.add, torch.float32, chains=16).to(dtype)
        assert compare(y, t, ref, "sum_scaled", sum_size) is None
        assert over_bound(scan_in(x, torch.add, torch.bfloat16).to(dtype), t, ref, "sum_scaled", sum_size) >= 2


def scan_states(x, elem, combine, finish, dtype=torch.float32, chains=64, carry_dtype=None):
    """An inclusive scan along the last dim of a state, as a multi-block kernel takes it: the row
    is cut into `chains` stretches, each folded from its first element, and each result combined
    with the state of the stretches before it, the carry. The state is kept in dtype, and the
    carry in carry_dtype if given."""
    x = x.float()
    n = x.shape[1]
    cut = -(-n // chains)

    def kept(state, d):
        return tuple(t.to(d).float() for t in state)

    out = torch.empty_like(x)
    carry = None
    for start in range(0, n, cut):
        s = None
        for k in range(start, min(start + cut, n)):
            s = elem(x[:, k]) if s is None else kept(combine(s, elem(x[:, k])), dtype)
            out[:, k] = finish(s if carry is None else combine(carry, s))
        carry = kept(s if carry is None else combine(carry, s), carry_dtype or dtype)
    return out


def prod_with_error(a, b):
    """(p, c): a product and the rounding error of the products so far, which an fma gives."""
    p = a[0] * b[0]
    return p, (a[0].double() * b[0].double() - p.double()).float() + (a[0] * b[1] + a[1] * b[0])


PROD = (lambda v: (v, torch.zeros_like(v)), prod_with_error, lambda s: s[0] + s[1])


def lse_combine(a, b):
    m = torch.maximum(a[0], b[0])
    return m, a[1] * (a[0] - m).exp() + b[1] * (b[0] - m).exp()


LSE = (lambda v: (v, torch.ones_like(v)), lse_combine, lambda s: s[0] + s[1].log())


def test_a_float32_cumprod_in_another_order_passes_and_a_16_bit_one_fails():
    # factors near 1, so that the products neither vanish nor overflow along 4099 elements
    x, t, ref, sum_size = scan_case("cumprod", "near_one", torch.float32)
    assert compare(scan_states(x, *PROD), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(scan_states(x, *PROD, dtype=torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


def split_with_carry(x, scan64, combine64, carry_dtype, chains=256):
    """A split line as a multi-block kernel takes it, with each stretch's own scan exact and the
    carry, the state of the stretches before, kept in carry_dtype."""
    x = x.double()
    out = torch.empty_like(x)
    cut = -(-x.shape[1] // chains)
    carry = None
    for start in range(0, x.shape[1], cut):
        s = scan64(x[:, start:start + cut])
        out[:, start:start + cut] = s if carry is None else combine64(carry[:, None], s)
        total = s[:, -1] if carry is None else combine64(carry, s[:, -1])
        carry = total.to(carry_dtype).double()
    return out.float()


# On split lines of 2^20 + 3, as in the dev cases. The review found that the old bounds, which
# grew with the count of elements, let a carry kept in bf16 pass at 0.40 (cumprod) and 0.28
# (logcumsumexp) of them. The right carry here is float64, standing in for the kernel's: a float32
# product with its rounding error, or logcumsumexp's float32 (max, sum) state taken to the log once.
def test_a_cumprod_with_a_16_bit_carry_fails():
    x, t, ref, sum_size = scan_case("cumprod", "near_one", torch.float32, n=2**20 + 3, rows=2)
    split = lambda d: split_with_carry(x, lambda v: v.cumprod(-1), torch.mul, d)
    assert compare(split(torch.float64), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(split(torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


def test_a_cumprod_a_few_ulps_off_fails():
    # The bound is 4 float32 ulps of the product, at any count of factors: a correct float32
    # algorithm carries each product's rounding error.
    x, t, ref, sum_size = scan_case("cumprod", "near_one", torch.float32, n=8)
    y = t.clone()
    y[:, -1] *= 1 + 16 * torch.finfo(torch.float32).eps
    assert compare(y, t, ref, "sum_scaled", sum_size) is not None


def test_a_float32_logcumsumexp_in_another_order_passes_and_a_16_bit_one_fails():
    x, t, ref, sum_size = scan_case("logcumsumexp", "normal", torch.float32)
    assert compare(scan_states(x, *LSE), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(scan_states(x, *LSE, dtype=torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


def test_a_logcumsumexp_with_a_16_bit_carry_fails():
    x, t, ref, sum_size = scan_case("logcumsumexp", "normal", torch.float32, n=2**20 + 3, rows=2)
    split = lambda d: split_with_carry(x, lambda v: v.logcumsumexp(-1), torch.logaddexp, d)
    assert compare(split(torch.float64), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(split(torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


# Values near -8: the result passes through 0 near the 3000th element, far below its max. The
# kernel rounds log(s), of size |m - result|, then adds m, so near 0 its error is a rounding of 8,
# not of the result. The review found that a sum size of 1 failed a correct float32 kernel there at
# 1.22 to 1.29 times the bound (1.75 here); the sum size is now the larger of 1 and |running max|,
# which puts it at 0.22 and still fails a bf16 state by thousands of times.
def test_a_float32_logcumsumexp_through_0_passes_and_a_16_bit_one_fails():
    x, t, ref, sum_size = scan_case("logcumsumexp", "below_zero", torch.float32)
    assert (ref[:, 0] < -7).all() and (ref[:, -1] > 0).all()
    assert compare(scan_states(x, *LSE), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(scan_states(x, *LSE, dtype=torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2


# With no float32 output the kernel runs each op without its error terms (ScanOp.narrow). A float32
# state there passes, and a bf16 state fails, on the bf16 rows of the dev cases.
def test_a_16_bit_output_from_a_float32_state_passes_and_from_a_16_bit_one_fails():
    plain_prod = (lambda v: (v,), lambda a, b: (a[0] * b[0],), lambda s: s[0])
    for name, values, n, state in (("cumprod", "near_one", 4099, plain_prod), ("logcumsumexp", "normal", 65536, LSE)):
        x, t, ref, sum_size = scan_case(name, values, torch.bfloat16, n=n)
        assert compare(scan_states(x, *state).bfloat16(), t, ref, "sum_scaled", sum_size) is None
        assert over_bound(scan_states(x, *state, dtype=torch.bfloat16).bfloat16(), t, ref, "sum_scaled", sum_size) >= 2


def scatter_add_case():
    """1024 src rows scattered into 4 rows: about 256 terms per place."""
    op = OPS["scatter_add"]
    gen = torch.Generator().manual_seed(0)
    x = torch.randn(4, 64, generator=gen).bfloat16()
    index = torch.randint(0, 4, (1024, 64), generator=gen)
    src = torch.randn(1024, 64, generator=gen).bfloat16()
    o = {"dim": 0}
    t = op.make_out(x, index, src, **o)
    op.torch_fn(x, index, src, out=t, **o)
    return x, index, src, t, op.ref64(x, index, src, **o), op.sum_size(x, index, src, **o)


def scatter_add_in(x, index, src, dtype, order):
    """scatter_add along dim 0 with each place's running sum kept in dtype, adding the src rows
    in the given order, as atomics might land."""
    out = x.to(dtype).clone()
    for i in order.tolist():
        out.scatter_add_(0, index[i:i + 1], src[i:i + 1].to(dtype))
    return out.to(x.dtype)


def test_a_float32_scatter_add_in_any_order_passes_and_a_16_bit_one_fails():
    # torch's own CUDA scatter_add on bf16 adds in bf16, so the check takes torch's float32
    # result rounded to bf16 as torch's result, and a bf16 accumulation fails against it.
    x, index, src, t, ref, sum_size = scatter_add_case()
    order = torch.randperm(1024, generator=torch.Generator().manual_seed(1))
    assert compare(scatter_add_in(x, index, src, torch.float32, order), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(scatter_add_in(x, index, src, torch.bfloat16, order), t, ref, "sum_scaled", sum_size) >= 2
