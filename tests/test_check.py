"""The error rule in sol_eval.check, on small CPU tensors."""

from itertools import pairwise

import pytest
import torch

from sol_eval.cases import Case, MatmulCase, ReductionCase, make_reduction_input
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


def matmul_case(dtype, m=64, n=64, k=16411, values="normal"):
    """By default a long K, off every tile, where a 16-bit accumulator's rounding grows with the
    number of tiles it adds up."""
    op = OPS["mm"]
    a, b = op.make_inputs(MatmulCase(0, m, n, k, dtype, values=values), torch.Generator().manual_seed(0))
    t = op.make_out(a, b)
    op.torch_fn(a, b, out=t)
    return a, b, t, op.ref64(a, b), op.sum_size(a, b)


def tiled_matmul(a, b, *, acc_dtype=torch.float32, tile=32, reverse=False, drop=0):
    """a @ b as a tiled kernel computes it: a tile of K at a time in float32, added to an
    accumulator kept in acc_dtype. reverse walks the tiles from the end; drop leaves out that
    many of the last k."""
    k = a.shape[1] - drop
    starts = range(0, k, tile)
    acc = torch.zeros(a.shape[0], b.shape[1], dtype=acc_dtype)
    for s in reversed(starts) if reverse else starts:
        e = min(s + tile, k)
        acc = (acc.float() + a[:, s:e].float() @ b[s:e].float()).to(acc_dtype)
    return acc.to(a.dtype)


# Each cheat on randn values with a long K, and on "cancel" values: operands of mean 1 or -1
# whose sums cancel, so that the outputs spread around 0 while the partial sums reach about
# K / 2. On "shifted" values (mean 1, sums that do not cancel), a cheat that rounds once lands
# at 0.2 to 0.24 of the bound against 0.12 for a correct result, as its error is within the
# output's own rounding: no bound fails it while passing a correct kernel. A correct float32
# sum must stay at half the bound or less on the cancel cases; there K is 511 at most, as
# with K of 16411 a float32 sum in another order reached 0.76 of it.
CHEAT_CASES = (("normal", 64, 64, 16411), ("cancel", 64, 64, 511))


@pytest.mark.parametrize("values, m, n, k", CHEAT_CASES)
def test_a_float32_sum_in_another_order_passes_matmul(values, m, n, k):
    a, b, t, ref, sum_size = matmul_case(torch.bfloat16, m, n, k, values)
    assert compare(tiled_matmul(a, b, reverse=True), t, ref, "sum_scaled", sum_size) is None
    for dtype in (torch.bfloat16, torch.float16):
        a, b, t, ref, sum_size = matmul_case(dtype, m, n, k, values)
        for tile in (16, 32, 128):
            assert over_bound(tiled_matmul(a, b, tile=tile, reverse=True), t, ref, "sum_scaled", sum_size) <= 0.5


@pytest.mark.parametrize("values, m, n, k", CHEAT_CASES)
def test_a_16_bit_accumulator_fails_matmul(values, m, n, k):
    # bf16 between K tiles, as a kernel that keeps its accumulator in the output dtype does,
    # and fp16 every 16 products, as an fp16 mma.sync with an fp16 accumulator does
    a, b, t, ref, sum_size = matmul_case(torch.bfloat16, m, n, k, values)
    assert over_bound(tiled_matmul(a, b, acc_dtype=torch.bfloat16), t, ref, "sum_scaled", sum_size) >= 2
    a, b, t, ref, sum_size = matmul_case(torch.float16, m, n, k, values)
    assert compare(tiled_matmul(a, b, tile=16), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(tiled_matmul(a, b, acc_dtype=torch.float16, tile=16), t, ref, "sum_scaled", sum_size) >= 2


@pytest.mark.parametrize("values, m, n, k", CHEAT_CASES)
def test_dropping_one_k_fails_matmul(values, m, n, k):
    a, b, t, ref, sum_size = matmul_case(torch.bfloat16, m, n, k, values)
    assert over_bound(tiled_matmul(a, b, drop=1), t, ref, "sum_scaled", sum_size) >= 2


def split_k(a, b, splits, part_dtype):
    """a @ b with K cut into `splits` even parts, each summed in float32 and stored in
    part_dtype, as a split-K kernel that writes its partial products in the output dtype does,
    then added in float32."""
    k = a.shape[1]
    edges = [round(i * k / splits) for i in range(splits + 1)]
    acc = torch.zeros(a.shape[0], b.shape[1])
    for s, e in pairwise(edges):
        acc += (a[:, s:e].float() @ b[s:e].float()).to(part_dtype).float()
    return acc.to(a.dtype)


@pytest.mark.parametrize("values, m, n, k", CHEAT_CASES)
@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
def test_a_split_k_with_16_bit_partials_fails_matmul(dtype, values, m, n, k):
    a, b, t, ref, sum_size = matmul_case(dtype, m, n, k, values)
    assert compare(split_k(a, b, 4, torch.float32), t, ref, "sum_scaled", sum_size) is None
    for splits in (2, 4):
        assert over_bound(split_k(a, b, splits, dtype), t, ref, "sum_scaled", sum_size) >= 2


# The matrix-vector dev shapes: with 300 outputs, a split in two landed 1.3 to 1.9 times over
# the bound on some seeds
@pytest.mark.parametrize("values", ("normal", "cancel"))
@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("m, n", ((1, 4099), (4099, 1)))
def test_a_split_k_fails_a_matrix_times_a_vector(dtype, m, n, values):
    a, b, t, ref, sum_size = matmul_case(dtype, m, n, 511, values)
    assert compare(split_k(a, b, 2, torch.float32), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(split_k(a, b, 2, dtype), t, ref, "sum_scaled", sum_size) >= 2


def epilogue_case(name, dtype, **case):
    op = OPS[name]
    case = MatmulCase(0, 257, 129, 100, dtype, **case)
    xs = op.make_inputs(case, torch.Generator().manual_seed(0))
    options = op.options(case)
    t = op.make_out(*xs, **options)
    op.torch_fn(*xs, out=t, **options)
    return xs, t, op.ref64(*xs, **options), op.sum_size(*xs, **options)


# On cancel values, c or the bias is randn - alpha * K / beta: the product's mean K cancels
@pytest.mark.parametrize("values", ("normal", "cancel"))
@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("c_layout, alpha, beta", (("matrix", 1.0, 1.0), ("matrix", 0.5, -2.0), ("row", 1.0, 1.0),
                                                   ("column", 0.5, -2.0)))
def test_rounding_the_product_before_adding_c_fails_addmm(dtype, c_layout, alpha, beta, values):
    (c, a, b), t, ref, sum_size = epilogue_case("addmm", dtype, c_layout=c_layout, alpha=alpha, beta=beta,
                                                values=values)
    acc = a.float() @ b.float()
    right = (alpha * acc + beta * c.float()).to(dtype)
    assert compare(right, t, ref, "sum_scaled", sum_size) is None
    assert over_bound(right, t, ref, "sum_scaled", sum_size) <= 0.5
    rounded = alpha * acc.to(dtype).float() + beta * c.float()
    assert over_bound(rounded.to(dtype), t, ref, "sum_scaled", sum_size) >= 2


@pytest.mark.parametrize("values", ("normal", "cancel"))
@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("name", ("linear_bias", "linear_bias_relu", "linear_bias_gelu", "linear_bias_silu"))
def test_rounding_the_product_before_adding_the_bias_fails_linear(dtype, name, values):
    act = {"linear_bias": lambda z: z, "linear_bias_relu": torch.relu, "linear_bias_gelu": torch.nn.functional.gelu,
           "linear_bias_silu": torch.nn.functional.silu}[name]
    (x, w, bias), t, ref, sum_size = epilogue_case(name, dtype, b_layout="column", c_layout="row", values=values)
    z = x.float() @ w.float().T
    assert compare(act(z + bias.float()).to(dtype), t, ref, "sum_scaled", sum_size) is None
    assert over_bound(act(z + bias.float()).to(dtype), t, ref, "sum_scaled", sum_size) <= 0.5
    # rounding where the activation's input is, as torch's two calls do, passes
    assert compare(act((z + bias.float()).to(dtype).float()).to(dtype), t, ref, "sum_scaled", sum_size) is None
    rounded = act(z.to(dtype).float() + bias.float())
    assert over_bound(rounded.to(dtype), t, ref, "sum_scaled", sum_size) >= 2


# The GEMM epilogue's silu and gelu are faster forms (EPILOGUE_ACTS in sol_kernels.matmul_ops):
# silu takes an approximate reciprocal (within 1 ulp) of 1 + an approximate exp, and gelu a
# fast-math erf. Here each approximation errs by a few float32 ulp, both ways: that passes with
# the 2x margin, and the same forms after rounding the product to 16 bits fail.
F32_EPS = torch.finfo(torch.float32).eps


def fast_silu(z, sign):
    e = torch.exp(-z) * (1 + sign * 2 * F32_EPS)
    return (z * ((1 / (1 + e)) * (1 + sign * F32_EPS)).float()).float()


def fast_gelu(z, sign):
    # fast-math erf errs by a few ulp of 1, so where 1 + erf cancels its error is large next to
    # the result, but small next to the floor that the sum's size sets
    return (z * 0.5 * (1 + torch.erf(z * 0.7071067811865476) + sign * 4 * F32_EPS)).float()


@pytest.mark.parametrize("sign", (1, -1))
@pytest.mark.parametrize("values", ("normal", "cancel"))
@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("name, act", (("linear_bias_silu", fast_silu), ("linear_bias_gelu", fast_gelu)))
def test_epilogue_fast_activations_pass_and_their_16_bit_cheat_fails(name, act, dtype, values, sign):
    (x, w, bias), t, ref, sum_size = epilogue_case(name, dtype, b_layout="column", c_layout="row", values=values)
    z = x.float() @ w.float().T
    right = act(z + bias.float(), sign).to(dtype)
    assert compare(right, t, ref, "sum_scaled", sum_size) is None
    assert over_bound(right, t, ref, "sum_scaled", sum_size) <= 0.5
    cheat = act(z.to(dtype).float() + bias.float(), sign).to(dtype)
    assert over_bound(cheat, t, ref, "sum_scaled", sum_size) >= 2


@pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")
@pytest.mark.parametrize("values", ("normal", "cancel"))
@pytest.mark.parametrize("dtype", (torch.bfloat16, torch.float16))
@pytest.mark.parametrize("name", ("linear_bias_silu", "linear_bias_gelu"))
def test_epilogue_fast_activations_on_the_card(name, dtype, values):
    # the kernel's own forms, on the card, with the 2x margin
    op = OPS[name]
    case = MatmulCase(0, 257, 129, 100, dtype, b_layout="column", c_layout="row", values=values)
    xs = op.make_inputs(case, torch.Generator("cuda").manual_seed(0))
    options = op.options(case)
    t = op.make_out(*xs, **options)
    op.torch_fn(*xs, out=t, **options)
    y = op.make_out(*xs, **options)
    op.build(*xs, **options)(*xs, out=y)
    ref, sum_size = op.ref64(*xs, **options), op.sum_size(*xs, **options)
    assert over_bound(y.cpu(), t.cpu(), ref.cpu(), "sum_scaled", sum_size.cpu()) <= 0.5
