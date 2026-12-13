"""The error rule in sol_eval.check, on small CPU tensors, and on the GPU where noted."""

import pytest
import torch

from sol_eval.cases import Case, ReductionCase, make_reduction_input
from sol_eval.check import MAX_DIFFERING, MIN_ELEMENTS_FOR_SHARE, bound, compare, error
from sol_eval.ops import NORM_EPS, OPS
from sol_kernels.elementwise_ops import SELU_ALPHA, SELU_SCALE

REF = torch.softmax(torch.randn(8, 100, generator=torch.Generator().manual_seed(0), dtype=torch.float64), dim=-1)


def over_bound(y, t, ref, rule, sum_size=None) -> float:
    """y's largest error as a multiple of its bound, measured as compare() measures it. Rule 5
    of docs/precision.md asks that a known cheat reach at least 2."""
    e_y, e_t = error(y, ref, rule, sum_size), error(t, ref, rule, sum_size)
    return (e_y / bound(e_t, rule)).max().item()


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


def test_integer_result_one_off_fails_under_a_relative_rule():
    # The elementwise ops' rule is "relative", made for floats. An integer result has one
    # right answer, so it is compared exactly whatever the op's rule.
    x = torch.randint(-100, 100, (1000,), generator=torch.Generator().manual_seed(0), dtype=torch.int32)
    t = x.abs()
    y = t.clone()
    assert compare(y, t, t, "relative") is None
    y[0] += 1
    assert compare(y, t, t, "relative") is not None


def kernel_steps(r):
    """Ops of the relative rule as sol_kernels computes them, with r applied to every step's
    result: the identity for the kernel's float32 steps, a rounding for a cheat's."""
    big = torch.tensor(SELU_ALPHA * SELU_SCALE, dtype=torch.float64)
    return {
        "sigmoid": lambda a: r(1 / r(1 + r(torch.exp(r(-a))))),
        "silu": lambda a: r(a / r(1 + r(torch.exp(r(-a))))),
        "sigmoid_backward": lambda dy, y: r(r(dy * r(1 - y)) * y),
        "logit_backward": lambda dy, x: torch.where((x < 0) | (x > 1), torch.nan, r(dy / r(x * r(1 - x)))),
        "softplus": lambda a: torch.where(a > 20, a, r(torch.log1p(r(torch.exp(a))))),
        "selu": lambda a: torch.where(a > 0, r(a * SELU_SCALE), r(r(torch.expm1(a)) * r(big))),
        "hypot": lambda a, b: r(torch.sqrt(r(a * a + r(b * b)))),
    }


def steps_in(dtype):
    return lambda v: v.to(dtype).float()


def elementwise_check(name, case, steps):
    """compare() of the op's steps on the case's inputs, and their error over the bound."""
    op = OPS[name]
    xs = op.make_inputs(case, torch.Generator().manual_seed(0))
    t = op.make_out(*xs)
    op.torch_fn(*xs, out=t)
    y = steps[name](*(x if x.dtype == torch.float64 else x.float() for x in xs)).to(t.dtype)
    ref = op.ref64(*xs)
    return compare(y, t, ref, "relative"), over_bound(y, t, ref, "relative")


@pytest.mark.parametrize("name", list(kernel_steps(None)))
@pytest.mark.parametrize("dtype", [torch.float16, torch.float32])
def test_bf16_steps_fail_each_relative_op(name, dtype):
    # rule 5: every step in float32 passes; every step in bf16 misses by 2x or more
    case = Case(63, 1021, dtype)
    assert elementwise_check(name, case, kernel_steps(lambda v: v))[0] is None
    assert elementwise_check(name, case, kernel_steps(steps_in(torch.bfloat16)))[1] >= 2


@pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")
@pytest.mark.parametrize("name", list(kernel_steps(None)))
@pytest.mark.parametrize("values", ["normal", "wide"])
def test_float32_steps_fail_on_float64(name, values):
    # rule 5 on the GPU, where the harness runs: a float64 result's reference is torch's own
    # CUDA result, which CPU torch's float64 math can differ from. The kernel passes by 2x
    # and the kernel's steps in float32 miss by 2x or more.
    op = OPS[name]
    xs = op.make_inputs(Case(63, 1021, torch.float64, values=values), torch.Generator("cuda").manual_seed(0))
    t = op.make_out(*xs)
    op.torch_fn(*xs, out=t)
    ref = op.ref64(*xs)
    y = op.make_out(*xs)
    op.build(*xs)(*xs, out=y)
    assert over_bound(y, t, ref, "relative") <= 0.5
    cheat = kernel_steps(steps_in(torch.float32))[name](*xs).to(t.dtype)
    assert over_bound(cheat, t, ref, "relative") >= 2


@pytest.mark.parametrize("name", ["sigmoid", "silu", "softplus", "sigmoid_backward"])
def test_fp16_steps_fail_on_wide_fp16_values(name):
    # Steps in the output's own 16-bit type pass plain values. Wide values push an fp16
    # step out of range or into subnormals for these ops; see docs/precision.md.
    case = Case(63, 1021, torch.float16, values="wide")
    assert elementwise_check(name, case, kernel_steps(lambda v: v))[0] is None
    assert elementwise_check(name, case, kernel_steps(steps_in(torch.float16)))[1] >= 2


@pytest.mark.parametrize("dtype", [torch.bfloat16, torch.float16, torch.float32, torch.float64])
def test_flushing_subnormals_fails(dtype):
    # rule 5: a kernel that flushes subnormal results to zero, as the GPU's fast modes do,
    # misses by 2x or more on the subnormal cases
    op = OPS["hypot"]
    xs = op.make_inputs(Case(63, 1021, dtype, values="subnormal"), torch.Generator().manual_seed(0))
    t = op.make_out(*xs)
    op.torch_fn(*xs, out=t)
    ref = op.ref64(*xs)
    flushed = torch.where(t.abs() < torch.finfo(dtype).tiny, 0, t)
    assert compare(t.clone(), t, ref, "relative") is None
    assert over_bound(flushed, t, ref, "relative") >= 2


@pytest.mark.parametrize("name", ["sigmoid", "silu", "softplus", "selu", "hypot"])
@pytest.mark.parametrize("dtype", [torch.bfloat16, torch.float16])
def test_16_bit_steps_fail_the_share_of_differing_elements(name, dtype):
    # rule 8: steps in the output's own 16-bit type stay within the per-element bound on bf16
    # outputs, but differ from torch on many more elements than MAX_DIFFERING allows. This
    # compares with CPU torch; logit_backward is left out because CPU torch rounds it
    # differently from CUDA torch (9.9% of bf16 elements), which the card run checks.
    op = OPS[name]
    assert op.max_differing == MAX_DIFFERING
    xs = op.make_inputs(Case(63, 1021, dtype), torch.Generator().manual_seed(0))
    t = op.make_out(*xs)
    op.torch_fn(*xs, out=t)
    ref = op.ref64(*xs)
    for steps, passes in [(kernel_steps(lambda v: v), True), (kernel_steps(steps_in(dtype)), False)]:
        y = steps[name](*(x.float() for x in xs)).to(t.dtype)
        failure = compare(y, t, ref, "relative", max_differing=op.max_differing)
        assert (failure is None) == passes, failure


def test_the_share_check_skips_small_outputs_and_ops_torch_rounds_in_16_bit():
    t = torch.ones(MIN_ELEMENTS_FOR_SHARE - 1, dtype=torch.bfloat16)
    y = t.clone()
    y[:10] = 1.0078125  # one bf16 ulp above 1, within the bound of 2
    assert compare(y, t, t.double(), "relative", max_differing=MAX_DIFFERING) is None
    t, y = torch.cat([t, t[:1]]), torch.cat([y, t[:1]])
    assert "differ from torch" in compare(y, t, t.double(), "relative", max_differing=MAX_DIFFERING)
    for name in ("tanh_backward", "sigmoid_backward", "softsign"):
        assert OPS[name].max_differing is None
