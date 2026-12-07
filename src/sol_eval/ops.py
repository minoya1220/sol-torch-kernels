"""The ops the harness can check and time. Each says how to make inputs for a case,
how torch computes it in the kernel's call form and in its usual call, its float64
reference, the bytes it must move, how to allocate its output, which error rule it is
checked with, and its cases. An op with several outputs (max with its indices, layer_norm
with its saved statistics) has a tuple of outputs, references and rules, one per output."""

from collections.abc import Callable
from dataclasses import dataclass, replace
from math import prod

import cutlass.cute as cute
import torch
import torch.nn.functional as F
from torch.nn.attention import SDPBackend

from sol_eval.cases import (AttentionCase, Case, ReductionCase, attention_dev_cases, attention_heldout_cases, dev_cases,
                            softmax_dev_cases, elementwise_dev_cases, elementwise_heldout_cases, heldout_cases,
                            make_attention_inputs, make_input, make_reduction_input, make_tensor, norm_dev_cases,
                            norm_heldout_cases, reduction_dev_cases, reduction_heldout_cases)
from sol_kernels.attention_bwd import attention_bwd_builder
from sol_kernels.attention_fwd import attention_fwd_builder
from sol_kernels.elementwise import elementwise_builder
from sol_kernels.elementwise_ops import ELEMENTWISE_OPS, ElementwiseOp
from sol_kernels.reduction import reduction_builder
from sol_kernels.reduction_ops import (AMAX_BWD, LAYER_NORM, NORM_INF_BWD, REDUCTION_OPS, RMS_NORM, STD_BWD, VAR_BWD,
                                       ReductionOp, layer_norm_bwd_builder, rms_norm_bwd_builder, sgn,
                                       softmax_bwd_builder, softmax_fwd_builder)
from sol_kernels.elementwise_ops import select as elementwise_select


@dataclass(frozen=True)
class Op:
    name: str
    build: Callable        # build(*inputs) -> fn, and fn(*inputs, out=) writes out
    make_inputs: Callable  # (case, generator) -> tuple of input tensors
    torch_fn: Callable     # torch in the same call form as fn, for the checks
    torch_call: Callable   # torch's usual call, without out=, which is what is timed
    ref64: Callable        # (*inputs) -> float64 result
    nbytes: Callable       # (*inputs, **options) -> bytes the op must read and write
    make_out: Callable     # (*inputs, **options) -> an empty output for fn to write
    rule: str | tuple      # the error rule in sol_eval.check, or one per output
    dev_cases: Callable    # () -> correctness cases
    heldout_cases: Callable
    perf_cases: list       # cases to time
    sum_size: Callable | None = None  # (*inputs) -> per element, the size of the terms of the sum it uses
    # A compute-bound op gives its FLOPs and the instruction it runs on, a key of the card's
    # flops_per_sm_clock in sol_eval/cards.py, and is then reported against that limit too.
    flops: Callable | None = None  # (*inputs, **options) -> FLOPs the op must do
    instruction: Callable = lambda *inputs: "bf16_f32acc"  # (*inputs) -> the key; it can follow the dtype
    # Keyword arguments of the call that are not tensors, such as a reduction's dim and
    # keepdim or attention's is_causal and scale. They go to build, torch_fn, torch_call,
    # ref64, sum_size, make_out, nbytes and flops.
    options: Callable = lambda case: {}
    torch_backend: Callable | None = None  # (*inputs, **options) -> which of torch's kernels its call runs


# 2^27 bf16 elements is 256 MiB per tensor, far above L2, while the float64
# reference for the softmax backward still fits on a 16 GB card
PERF_ELEMENTS = 2**27
SOFTMAX_PERF_CASES = [Case(PERF_ELEMENTS // n, n, torch.bfloat16)
                      for n in (128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072)]


def fwd_inputs(case: Case, gen: torch.Generator):
    return (make_tensor(case, gen),)


def fwd_torch(X, *, out):
    return torch.ops.aten._softmax.out(X, -1, False, out=out)


def fwd_torch_call(X):
    return torch.softmax(X, -1)


def fwd_ref64(X):
    return torch.softmax(X.double(), dim=-1)


def bwd_inputs(case: Case, gen: torch.Generator):
    # Y must be a real softmax output; it is written in place to keep the case's offset
    Y = make_tensor(case, gen)
    Y.copy_(torch.softmax(Y, dim=-1))
    dY = make_tensor(replace(case, values="normal"), gen)
    return Y, dY


def bwd_torch(Y, dY, *, out):
    return torch.ops.aten._softmax_backward_data.out(dY, Y, -1, Y.dtype, grad_input=out)


def bwd_torch_call(Y, dY):
    return torch.ops.aten._softmax_backward_data(dY, Y, -1, Y.dtype)


def bwd_ref64(Y, dY):
    Y, dY = Y.double(), dY.double()
    return Y * (dY - (Y * dY).sum(dim=-1, keepdim=True))


def bwd_sum_size(Y, dY):
    # dX_i = Y_i (dY_i - S): S's rounding error reaches dX_i times Y_i
    Y, dY = Y.double(), dY.double()
    return Y.abs() * (Y * dY).abs().sum(dim=-1, keepdim=True)


def gelu_backward_size(dy, x):
    # dy (cdf + x pdf), with cdf = (1 + erf) / 2: the result adds four terms, and erf near -1
    # and the two halves near x = -0.75 cancel
    dy, x = dy.double(), x.double()
    pdf = torch.exp(-0.5 * x * x) * (0.5 * (2 / torch.pi) ** 0.5)
    return dy.abs() * (0.5 * (1 + torch.erf(x * 0.5**0.5).abs()) + (x * pdf).abs())


def gelu_tanh_backward_size(dy, x):
    # dy ((1 + t) / 2 + x / 2 (1 - t^2) inner'), whose 1 + t and 1 - t^2 cancel as t nears -1
    # or 1, and whose two halves cancel near x = -0.75
    dy, x = dy.double(), x.double()
    beta, kappa = (2 / torch.pi) ** 0.5, 0.044715
    t = torch.tanh(beta * (x + kappa * x**3))
    return dy.abs() * (0.5 * (1 + t.abs()) + (0.5 * x * beta * (1 + 3 * kappa * x * x)).abs() * (1 + t * t))


def mish_backward_size(dy, x):
    # dy (t + x sigmoid(x) (1 - t^2)) with t = tanh(softplus(x)): 1 - t^2 cancels for large
    # x, and the two halves near x = -1.19
    dy, x = dy.double(), x.double()
    t = torch.tanh(F.softplus(x))
    return dy.abs() * (t.abs() + (x * torch.sigmoid(x)).abs() * (1 + t * t))


# The elementwise ops whose result is a sum of terms that can cancel: rule 3 of
# docs/precision.md measures them against the size of those terms (terms_scaled)
ELEMENTWISE_SUM_SIZES = {
    "gelu_backward": gelu_backward_size,
    "gelu_tanh_backward": gelu_tanh_backward_size,
    "mish_backward": mish_backward_size,
}


def elementwise(e: ElementwiseOp) -> Op:
    """The harness op for an entry of sol_kernels.elementwise_ops. Input i of a case comes
    from cases.make_input; a bool input is that tensor > 0. torch, run on meta tensors,
    gives the output's shape, strides and promoted dtype."""

    def make_inputs(case: Case, gen: torch.Generator):
        xs = [make_input(case, i, gen) for i in range(e.arity)]
        return tuple(x > 0 if i in e.bool_inputs else x for i, x in enumerate(xs))

    def out_meta(*xs):
        return e.torch_fn(*(x.to("meta") for x in xs))

    def build(*xs):
        out = out_meta(*xs)
        # torch rounds every input to the common dtype before computing. That is the
        # output dtype, except for a comparison, whose output is bool.
        common = torch.result_type(*xs) if out.dtype == torch.bool else out.dtype
        return elementwise_builder(e.f, *xs, out_like=out, common_dtype=common)

    def ref64(*xs):
        return e.torch_fn(*(x.double() if x.is_floating_point() else x for x in xs))

    def torch_accepts(case):  # torch.lerp, for one, rejects mixed dtypes
        try:
            out_meta(*make_inputs(replace(case, rows=2, cols=3), torch.Generator()))
        except RuntimeError:
            return False
        return True

    perf = Case(PERF_ELEMENTS // 4096, 4096, torch.bfloat16)
    perf_cases = [perf, replace(perf, layouts=("offset",) * e.arity)]
    if e.arity > 1:
        perf_cases.append(replace(perf, layouts=("contiguous", "row", "contiguous")[:e.arity]))

    return Op(e.name, build, make_inputs, e.torch_fn, e.torch_fn, ref64,
              nbytes=lambda *xs: sum(x.nbytes for x in xs) + out_meta(*xs).nbytes,
              make_out=lambda *xs: torch.empty_like(out_meta(*xs), device=xs[0].device),
              rule="exact" if e.exact else "terms_scaled" if e.name in ELEMENTWISE_SUM_SIZES else "relative",
              sum_size=ELEMENTWISE_SUM_SIZES.get(e.name),
              dev_cases=lambda: [c for c in elementwise_dev_cases(e.arity) if torch_accepts(c)],
              heldout_cases=lambda: [c for c in elementwise_heldout_cases(e.arity) if torch_accepts(c)],
              perf_cases=perf_cases)


def as_tuple(x):
    return x if isinstance(x, tuple) else (x,)


def reduced_dims(x, dim) -> tuple:
    """dim as a sorted tuple of non-negative dims; None is every dim."""
    if dim is None:
        return tuple(range(x.dim()))
    return tuple(sorted(d % max(x.dim(), 1) for d in as_tuple(dim)))


def reduced_count(x, dim) -> int:
    return prod(x.shape[d] for d in reduced_dims(x, dim))


# The size of the summed terms that each float output of a reduction depends on, in float64
# and in the output's units (see docs/eval-design.md): an output may carry a float32 sum's
# rounding error of terms of that size. Each is (x, dim, keepdim, **options) -> one tensor per
# output. The other reductions pick an element of the input or follow from comparisons alone,
# so their outputs must equal torch's.
def mean_size(x, dim, keepdim):
    return x.abs().mean(reduced_dims(x, dim), keepdim=keepdim)


def var_size(x, dim, keepdim, correction):
    """var = sum((x - m)^2) / (n - correction). Besides the squares, every term (x - m) carries
    the error of the mean m, whose sum size is mean(|x|)."""
    dims = reduced_dims(x, dim)
    dev = x - x.mean(dims, keepdim=True)
    size = dev.square().sum(dims, keepdim=keepdim) + 2 * mean_size(x, dim, keepdim) * dev.abs().sum(dims, keepdim=keepdim)
    return size / max(reduced_count(x, dim) - correction, 0)


def std_size(x, dim, keepdim, correction):  # std = sqrt(var), so an error d in var is d / (2 std) in std
    std = x.var(reduced_dims(x, dim), correction=correction, keepdim=keepdim).sqrt()
    return torch.where(std > 0, var_size(x, dim, keepdim, correction) / (2 * std), 0.0)


def norm2_size(x, dim, keepdim):  # the norm is sqrt(s) for s = sum(x^2), of size s
    return torch.linalg.vector_norm(x, 2, reduced_dims(x, dim), keepdim) / 2


REDUCTION_SUM_SIZES = {
    "sum": lambda x, dim, keepdim: x.abs().sum(reduced_dims(x, dim), keepdim=keepdim),
    "mean": mean_size,
    "var": var_size,
    "std": std_size,
    "var_mean": lambda x, dim, keepdim, correction: (var_size(x, dim, keepdim, correction), mean_size(x, dim, keepdim)),
    "std_mean": lambda x, dim, keepdim, correction: (std_size(x, dim, keepdim, correction), mean_size(x, dim, keepdim)),
    "norm1": lambda x, dim, keepdim: torch.linalg.vector_norm(x, 1, reduced_dims(x, dim), keepdim),
    "norm2": norm2_size,
    # log(s) for s = sum(exp(x - max)), so an error of s's size moves the result by 1
    "logsumexp": lambda x, dim, keepdim: torch.ones_like(torch.logsumexp(x, reduced_dims(x, dim), keepdim)),
}

# torch's var_mean on CPU takes the mean from Welford's update along some dims, so it gives NaN
# for a mean over an inf; the reference takes it from the sum
def var_mean_ref(sqrt):
    def ref(x, dim, keepdim, correction):
        dims = reduced_dims(x, dim)
        var = x.var(dims, correction=correction, keepdim=keepdim)
        return var.sqrt() if sqrt else var, x.mean(dims, keepdim=keepdim)
    return ref


REDUCTION_REFERENCES = {"var_mean": var_mean_ref(False), "std_mean": var_mean_ref(True)}

# bf16 at 2^27 elements: rows, a few very long rows (the split path), columns, and all of it
REDUCTION_PERF_CASES = [ReductionCase((2**15, 2**12), -1, torch.bfloat16), ReductionCase((2**4, 2**23), -1, torch.bfloat16),
                        ReductionCase((2**12, 2**15), 0, torch.bfloat16), ReductionCase((2**27,), None, torch.bfloat16)]


def reduction(r: ReductionOp) -> Op:
    """The harness op for an entry of sol_kernels.reduction_ops. torch, run on meta tensors,
    gives the outputs' shapes, strides and dtypes."""

    def options(case):
        return {"dim": case.dim, "keepdim": case.keepdim} | {name: getattr(case, name) for name in r.options}

    def out_meta(x, **o):
        return as_tuple(r.torch_call(x.to("meta"), **o))

    def build(x, **o):
        return reduction_builder(r, x, dims=reduced_dims(x, o["dim"]), outs_like=out_meta(x, **o), params=r.params(**o))

    def torch_fn(x, *, out, **o):  # torch has no out= form of some of these, so this copies its result
        for y, t in zip(out, as_tuple(r.torch_call(x, **o))):
            y.copy_(t)

    def ref64(x, **o):
        return as_tuple(REDUCTION_REFERENCES.get(r.name, r.torch_call)(x.double() if x.is_floating_point() else x, **o))

    def sum_size(x, **o):
        return as_tuple(REDUCTION_SUM_SIZES[r.name](x.double(), **o))

    def make_out(x, **o):
        return tuple(torch.empty_strided(t.shape, t.stride(), dtype=t.dtype, device=x.device) for t in out_meta(x, **o))

    def wanted(case):
        """Whether the op is checked on this case: torch must accept it (max takes one dim, amax
        no empty reduction), and only var and std take a correction."""
        if case.correction != 1 and "correction" not in r.options:
            return False
        small = replace(case, shape=tuple(min(n, 2) for n in case.shape), layout="contiguous")
        try:
            r.torch_call(make_reduction_input(small, torch.Generator()), **options(small))
            out_meta(torch.empty(case.shape, device="meta"), **options(case))  # some checks see the shape
        except (RuntimeError, IndexError, TypeError):
            return False
        return True

    n_out = len(out_meta(torch.empty(2, 2), dim=-1, keepdim=False, **{name: 1 for name in r.options}))
    rule = ("sum_scaled" if r.name in REDUCTION_SUM_SIZES else "exact",) * n_out
    return Op(r.name, build, lambda case, gen: (make_reduction_input(case, gen),), torch_fn, r.torch_call, ref64,
              nbytes=lambda x, **o: x.nbytes + sum(t.nbytes for t in out_meta(x, **o)), make_out=make_out, rule=rule,
              dev_cases=lambda: [c for c in reduction_dev_cases(r.bool_input) if wanted(c)],
              heldout_cases=lambda: [c for c in reduction_heldout_cases(r.bool_input) if wanted(c)],
              perf_cases=[c for c in REDUCTION_PERF_CASES if wanted(c)],
              sum_size=sum_size if r.name in REDUCTION_SUM_SIZES else None, options=options)


# layer_norm and rms_norm over the last dim of the softmax cases and shifted rows, with a weight (and a bias)
# of the row's length. They return the statistics their backward reads.
NORM_EPS = 1e-5
NORM_PERF_CASES = [Case(PERF_ELEMENTS // n, n, torch.bfloat16) for n in (128, 1024, 4096, 8192, 32768)]


def norm_inputs(case: Case, gen: torch.Generator, n_params: int):
    params = [make_tensor(replace(case, rows=1, offset=0, values="normal"), gen)[0] for _ in range(n_params)]
    return make_tensor(case, gen), *params


def layer_norm_torch(x, w, b):
    return torch.native_layer_norm(x, x.shape[-1:], w, b, NORM_EPS)


def layer_norm_ref64(x, w, b):
    """The closed form in float64. torch's own kernels take the mean from Welford's update,
    which turns NaN at the first inf, and whether it does depends on the order."""
    x, w, b = x.double(), w.double(), b.double()
    m = x.mean(-1, keepdim=True)
    r = ((x - m).square().mean(-1, keepdim=True) + NORM_EPS).rsqrt()
    return (x - m) * r * w + b, m, r


def layer_norm_sum_size(x, w, b):
    """out = (x - m) r w + b for r = (v + eps)^-1/2. An error d in the mean m moves out by
    |w| r d; an error d in the variance v moves r by r d / (2 (v + eps)), and so out - b by
    (out - b) d / (2 (v + eps)). The saved mean and r carry the same errors."""
    x, w, b = x.double(), w.double(), b.double()
    n = x.shape[-1]
    m = x.mean(-1, keepdim=True)
    mean_size = x.abs().mean(-1, keepdim=True)
    var = (x - m).square().mean(-1, keepdim=True)
    var_size = ((x - m).square().sum(-1, keepdim=True) + 2 * mean_size * (x - m).abs().sum(-1, keepdim=True)) / n
    r = (var + NORM_EPS).rsqrt()
    out = (x - m) * r * w + b
    return w.abs() * r * mean_size + (out - b).abs() * var_size / (2 * (var + NORM_EPS)), mean_size, r * var_size / (2 * (var + NORM_EPS))


def rms_norm_torch(x, w):
    return torch.ops.aten._fused_rms_norm(x, x.shape[-1:], w, NORM_EPS)


def rms_norm_ref64(x, w):
    """The closed form in float64, which is 0 for r where mean(x^2) is inf. torch's own
    kernels need not give that."""
    x, w = x.double(), w.double()
    r = (x.square().mean(-1, keepdim=True) + NORM_EPS).rsqrt()
    return x * r * w, r


def rms_norm_sum_size(x, w):
    """out = x r w for r = (s + eps)^-1/2 and s = mean(x^2), whose terms are positive."""
    x, w = x.double(), w.double()
    s = x.square().mean(-1, keepdim=True)
    r = (s + NORM_EPS).rsqrt()
    return (x * r * w).abs() * s / (2 * (s + NORM_EPS)), r * s / (2 * (s + NORM_EPS))


def norm(name, fused, torch_call, ref64, n_params, sum_size) -> Op:
    def out_meta(*xs):
        return torch_call(*(x.to("meta") for x in xs))

    def torch_fn(*xs, out):
        for y, t in zip(out, torch_call(*xs)):
            y.copy_(t)

    def make_out(*xs):
        return tuple(torch.empty_strided(t.shape, t.stride(), dtype=t.dtype, device=xs[0].device) for t in out_meta(*xs))

    def build(x, *params):
        return reduction_builder(fused, x, *params, dims=(x.dim() - 1,), outs_like=out_meta(x, *params), params=(NORM_EPS,))

    def sizes(*xs):  # 0 where the row's statistics overflow: then out is x * 0 or NaN
        return tuple(t.nan_to_num(0.0, 0.0, 0.0) for t in sum_size(*xs))

    return Op(name, build, lambda case, gen: norm_inputs(case, gen, n_params), torch_fn, torch_call,
              ref64,
              nbytes=lambda *xs: sum(x.nbytes for x in xs) + sum(t.nbytes for t in out_meta(*xs)), make_out=make_out,
              rule=("sum_scaled",) * len(out_meta(*norm_inputs(Case(2, 2, torch.float32), torch.Generator(), n_params))),
              dev_cases=norm_dev_cases, heldout_cases=norm_heldout_cases, perf_cases=NORM_PERF_CASES, sum_size=sizes)


# Their backward, from the statistics the forward saved, with dy as normal values. With
# g = dy w and xhat = (x - mean) rstd (x rstd for rms_norm),
#     dx = rstd (g - mean(g) - xhat mean(g xhat)),  dw = sum over rows of dy xhat,  db = sum of dy.
def layer_norm_bwd_inputs(case: Case, gen: torch.Generator):
    x, w, b = norm_inputs(case, gen, 2)
    dy = make_tensor(replace(case, values="normal"), gen)
    return dy, x, w, b, *layer_norm_torch(x, w, b)[1:]


def layer_norm_bwd_torch(dy, x, w, b, mean, rstd):
    return torch.ops.aten.native_layer_norm_backward(dy, x, x.shape[-1:], mean, rstd, w, b, [True] * 3)


def layer_norm_bwd_ref64(dy, x, w, b, mean, rstd):
    return layer_norm_bwd_torch(*(t.double() for t in (dy, x, w, b, mean, rstd)))


def layer_norm_bwd_sum_size(dy, x, w, b, mean, rstd):
    """dx's two means are sums of g and g xhat, whose errors reach dx times rstd and rstd xhat."""
    dy, x, w, mean, r = (t.double() for t in (dy, x, w, mean, rstd))
    g, xhat = dy * w, (x - mean) * r
    dx = r * (g.abs() + g.abs().mean(-1, keepdim=True) + xhat.abs() * (g * xhat).abs().mean(-1, keepdim=True))
    rows = tuple(range(x.dim() - 1))
    return dx, (dy * xhat).abs().sum(rows), dy.abs().sum(rows)


def rms_norm_bwd_inputs(case: Case, gen: torch.Generator):
    x, w = norm_inputs(case, gen, 1)
    dy = make_tensor(replace(case, values="normal"), gen)
    return dy, x, w, rms_norm_torch(x, w)[1]


def rms_norm_bwd_torch(dy, x, w, rstd):
    return torch.ops.aten._fused_rms_norm_backward(dy, x, x.shape[-1:], rstd, w, [True, True])


def rms_norm_bwd_ref64(dy, x, w, rstd):
    """The closed form in float64: torch's float64 rms_norm backward runs only on CUDA."""
    dy, x, w, r = (t.double() for t in (dy, x, w, rstd))
    g, xhat = dy * w, x * r
    return r * (g - xhat * (g * xhat).mean(-1, keepdim=True)), (dy * xhat).sum(tuple(range(x.dim() - 1)))


def rms_norm_bwd_sum_size(dy, x, w, rstd):
    dy, x, w, r = (t.double() for t in (dy, x, w, rstd))
    g, xhat = dy * w, x * r
    dx = r * (g.abs() + xhat.abs() * (g * xhat).abs().mean(-1, keepdim=True))
    return dx, (dy * xhat).abs().sum(tuple(range(x.dim() - 1)))


def norm_bwd(name, builder, make_inputs, torch_call, ref64, sum_size, n_params) -> Op:
    """n_params: 2 for layer_norm (dw and db), 1 for rms_norm (dw)."""
    def torch_fn(*xs, out):
        for y, t in zip(out, torch_call(*xs)):
            y.copy_(t)

    def make_out(dy, x, w, *rest):
        return (torch.empty_like(x),) + tuple(torch.empty_like(w) for _ in range(n_params))

    def nbytes(dy, x, w, *rest):  # layer_norm's bias gives db its shape and is not read
        stats = rest[n_params - 1:]
        return (2 * dy.nbytes + x.nbytes + (1 + n_params) * w.nbytes + sum(t.nbytes for t in stats))

    def sizes(*xs):  # 0 where a row's statistics are not finite; dx is NaN there
        return tuple(t.nan_to_num(0.0, 0.0, 0.0) for t in sum_size(*xs))

    return Op(name, builder, make_inputs, torch_fn, torch_call, ref64, make_out=make_out,
              rule=("sum_scaled",) * (1 + n_params), nbytes=nbytes, dev_cases=norm_dev_cases,
              heldout_cases=norm_heldout_cases,
              perf_cases=NORM_PERF_CASES, sum_size=sizes)


# The backward of the reductions over the last dim, from x, the forward's result r and its
# gradient dy, on the softmax cases. torch's call is the formula its autograd runs, in
# torch/csrc/autograd/FunctionsManual.cpp, op by op at the input's dtype; the reference is the
# same formula in float64. sum's backward is dy expanded, a view with nothing to compute.
# amax's count is rounded to x's dtype before torch divides by it, and the kernels' is not, so
# it is checked as relative and not exact.
CORRECTION = 1  # var and std


def last(t):  # r or dy as a column, to broadcast along each row
    return t.unsqueeze(-1)


def var_formula(x, dy):
    return (2.0 / (x.shape[-1] - CORRECTION)) * last(dy) * (x - x.mean(-1, keepdim=True))


REDUCTION_BWD = {
    # name: (forward, torch's backward formula, rule)
    "mean_bwd": (lambda x: x.mean(-1), lambda x, r, dy: last(dy).expand(x.shape) / x.shape[-1], "relative"),
    "amax_bwd": (lambda x: x.amax(-1), lambda x, r, dy: (last(dy) / (last(r) == x).sum(-1, keepdim=True)) * (last(r) == x),
                 "relative"),
    "amin_bwd": (lambda x: x.amin(-1), lambda x, r, dy: (last(dy) / (last(r) == x).sum(-1, keepdim=True)) * (last(r) == x),
                 "relative"),
    "var_bwd": (lambda x: x.var(-1, correction=CORRECTION), lambda x, r, dy: var_formula(x, dy), "sum_scaled"),
    "std_bwd": (lambda x: x.std(-1, correction=CORRECTION),
                lambda x, r, dy: var_formula(x, (dy / (r * 2)).masked_fill(r == 0, 0)), "sum_scaled"),
    "norm1_bwd": (lambda x: torch.linalg.vector_norm(x, 1, -1), lambda x, r, dy: x.sgn() * last(dy), "exact"),
    "norm2_bwd": (lambda x: torch.linalg.vector_norm(x, 2, -1),
                  lambda x, r, dy: last(dy) * (x / last(r)).masked_fill(last(r) == 0, 0), "relative"),
    "norm_inf_bwd": (lambda x: torch.linalg.vector_norm(x, float("inf"), -1),
                     lambda x, r, dy: x.sgn() * ((last(dy) / ((x.abs() == last(r)) | x.isnan()).sum(-1, keepdim=True))
                                                 * ((x.abs() == last(r)) | x.isnan())), "relative"),
    "logsumexp_bwd": (lambda x: x.logsumexp(-1), lambda x, r, dy: last(dy) * (x - last(r)).exp(), "relative"),
}


def reduction_bwd_build(name, x, r, dy):
    """The kernel: the ones that reduce again on the reduction builder, the others elementwise."""
    out = torch.empty_like(x, device="meta")
    fused = {"amax_bwd": AMAX_BWD, "amin_bwd": AMAX_BWD, "norm_inf_bwd": NORM_INF_BWD, "var_bwd": VAR_BWD,
             "std_bwd": STD_BWD}
    if name in fused:
        fn = reduction_builder(fused[name], x, last(r), last(dy), dims=(x.dim() - 1,), outs_like=(out,),
                               params=(float(CORRECTION),))
        return lambda x, r, dy, *, out: fn(x, last(r), last(dy), out=(out,))
    if name == "mean_bwd":  # torch divides by a scalar as a product with its float32 reciprocal
        inv_n = torch.tensor(1.0, device=x.device) / x.shape[-1]
        fn = elementwise_builder(lambda dy, s: dy * s, last(dy).expand(x.shape), inv_n, out_like=out,
                                 common_dtype=torch.float32)
        return lambda x, r, dy, *, out: fn(last(dy).expand(x.shape), inv_n, out=out)
    f = {"norm1_bwd": lambda x, r, dy: sgn(x) * dy,
         "norm2_bwd": lambda x, r, dy: dy * elementwise_select(r == 0.0, 0.0, x / r),
         "logsumexp_bwd": lambda x, r, dy: dy * cute.math.exp(x - r)}[name]
    fn = elementwise_builder(f, x, last(r), last(dy), out_like=out, common_dtype=torch.float32)
    return lambda x, r, dy, *, out: fn(x, last(r), last(dy), out=out)


def reduction_bwd(name) -> Op:
    forward, formula, rule = REDUCTION_BWD[name]

    def make_inputs(case, gen):
        x = make_tensor(case, gen)
        return x, forward(x), make_tensor(replace(case, cols=1, offset=0, values="normal"), gen)[:, 0]

    def sum_size(x, r, dy):
        """var and std: x - mean carries the float32 mean's error, the size of the mean of |x|."""
        x, r, dy = x.double(), r.double(), dy.double()
        g = dy if name == "var_bwd" else (dy / (2 * r)).masked_fill(r == 0, 0)
        c = 2.0 / (x.shape[-1] - CORRECTION)
        size = (c * last(g)).abs() * ((x - x.mean(-1, keepdim=True)).abs() + x.abs().mean(-1, keepdim=True))
        return size.nan_to_num(0.0, 0.0, 0.0)

    def nbytes(x, r, dy):
        """The gradient written, dy and r read, and x read except by mean's, which never needs it."""
        return (1 if name == "mean_bwd" else 2) * x.nbytes + r.nbytes + dy.nbytes

    return Op(name, lambda x, r, dy: reduction_bwd_build(name, x, r, dy), make_inputs,
              lambda x, r, dy, *, out: out.copy_(formula(x, r, dy)), formula,
              lambda x, r, dy: formula(x.double(), r.double(), dy.double()), make_out=lambda x, r, dy: torch.empty_like(x),
              rule=rule, nbytes=nbytes, dev_cases=dev_cases,
              heldout_cases=heldout_cases, perf_cases=NORM_PERF_CASES,
              sum_size=sum_size if rule == "sum_scaled" else None)


def attention_torch_call(q, k, v, *, is_causal, scale):
    return F.scaled_dot_product_attention(q, k, v, is_causal=is_causal, scale=scale,
                                          enable_gqa=q.shape[1] != k.shape[1])


def attention_torch(q, k, v, *, out, is_causal, scale):
    # torch has no out= form of attention, so the check copies its result; only the
    # usual call is timed
    return out.copy_(attention_torch_call(q, k, v, is_causal=is_causal, scale=scale))


def attention_scores64(q, k, *, is_causal, scale):
    """The float64 scaled scores S, -inf where the mask hides a key, for one batch, head and
    block of query rows at a time, so that S fits on the card at the perf shapes. Yields
    (batch, head, rows, S)."""
    scale = q.shape[-1] ** -0.5 if scale is None else scale
    group = q.shape[1] // k.shape[1]
    sq, sk = q.shape[2], k.shape[2]
    block = max(1, 2**25 // sk)  # 256 MiB of float64 scores
    for b in range(q.shape[0]):
        for h in range(q.shape[1]):
            kh = k[b, h // group].double()
            for start in range(0, sq, block):
                rows = slice(start, min(start + block, sq))
                s = q[b, h, rows].double() @ kh.T * scale
                if is_causal:  # torch's causal mask: query i sees keys 0..i, also when Sq != Sk
                    i = torch.arange(rows.start, rows.stop, device=q.device)[:, None]
                    s.masked_fill_(torch.arange(sk, device=q.device) > i, float("-inf"))
                yield b, h, rows, s


def attention_probs64(q, k, v, *, is_causal, scale):
    """The float64 softmax probabilities P, and the V they weight, a block of query rows at a
    time as in attention_scores64. Yields (batch, head, rows, P, V)."""
    group = q.shape[1] // k.shape[1]
    for b, h, rows, s in attention_scores64(q, k, is_causal=is_causal, scale=scale):
        e = (s - s.amax(dim=-1, keepdim=True)).exp()
        yield b, h, rows, e / e.sum(dim=-1, keepdim=True), v[b, h // group].double()


def attention_ref64(q, k, v, *, is_causal, scale):
    out = torch.empty(q.shape, dtype=torch.float64, device=q.device)
    for b, h, rows, p, vh in attention_probs64(q, k, v, is_causal=is_causal, scale=scale):
        out[b, h, rows] = p @ vh
    return out


def attention_sum_size(q, k, v, *, is_causal, scale):
    # O_id = sum_j P_ij V_jd. A correct 16-bit kernel rounds each P_ij once to the input
    # dtype, and those roundings add up like a random walk: to the root sum of squares of
    # the terms, not to the sum of their sizes.
    out = torch.empty(q.shape, dtype=torch.float64, device=q.device)
    for b, h, rows, p, vh in attention_probs64(q, k, v, is_causal=is_causal, scale=scale):
        out[b, h, rows] = (p * p @ (vh * vh)).sqrt()
    return out


def attention_nbytes(q, k, v, *, is_causal, scale):
    # q, k and v read once and O written once: the least any kernel can move
    return 2 * q.nbytes + k.nbytes + v.nbytes


def attention_flops(q, k, v, *, is_causal, scale):
    """Two matmuls, S = Q K^T and O = P V, of 2 FLOPs per multiply-add over every (query, key)
    pair the op scores. Causal scores key j for query i only if j <= i: about half the pairs."""
    batch, heads, sq, d = q.shape
    sk = k.shape[2]
    pairs = sum(min(i + 1, sk) for i in range(sq)) if is_causal else sq * sk
    return 4 * batch * heads * pairs * d


def attention_backend(q, k, v, *, is_causal, scale):
    """The kernel torch's dispatcher picks for this call: flash, efficient, cudnn or math."""
    choice = torch._fused_sdp_choice(q, k, v, None, 0.0, is_causal, scale=scale, enable_gqa=q.shape[1] != k.shape[1])
    return SDPBackend(choice).name.lower()


# The kernel's mma.sync for each input dtype, which accumulates in float32: its key in sol_eval.cards
MMA_F32ACC = {torch.bfloat16: "bf16_f32acc", torch.float16: "fp16_f32acc"}

# Compute-bound at these shapes: about 2 * S FLOPs per byte of q, k, v and O. Two head dims,
# full and causal, one grouped-query shape and one in float16.
ATTENTION_PERF_CASES = [AttentionCase(b, h, kv, s, s, d, dtype, causal, seed=1)
                        for b, h, kv, s, d, dtype in ((4, 16, 16, 4096, 64, torch.bfloat16),
                                                      (4, 16, 16, 4096, 128, torch.bfloat16),
                                                      (1, 8, 8, 16384, 128, torch.bfloat16),
                                                      (4, 32, 8, 4096, 128, torch.bfloat16),
                                                      (4, 16, 16, 4096, 128, torch.float16))
                        for causal in (False, True)]



def attention_bwd_inputs(case: AttentionCase, gen: torch.Generator):
    """q, k and v, the output O rounded from float64 to the input dtype, its gradient dO, and
    the float32 log-sum-exp of each row's scaled scores, as the forward saves them."""
    q, k, v = make_attention_inputs(case, gen)
    do = torch.randn(q.shape, generator=gen, device=gen.device).to(q.dtype)
    o = attention_ref64(q, k, v, is_causal=case.causal, scale=case.scale).to(q.dtype)
    lse = torch.empty(q.shape[:3], dtype=torch.float32, device=q.device)
    for b, h, rows, s in attention_scores64(q, k, is_causal=case.causal, scale=case.scale):
        lse[b, h, rows] = s.logsumexp(dim=-1).float()
    return q, k, v, o, do, lse


def attention_bwd_torch(q, k, v, o, do, lse, *, out, is_causal, scale):
    """torch's gradients at the input dtype: autograd through its forward and backward. It
    recomputes O and the log-sum-exp itself."""
    q, k, v = (t.detach().requires_grad_() for t in (q, k, v))
    with torch.enable_grad():
        y = attention_torch_call(q, k, v, is_causal=is_causal, scale=scale)
        for g, t in zip(out, torch.autograd.grad(y, (q, k, v), do)):
            g.copy_(t)


def attention_bwd_torch_call(q, k, v, o, do, lse, *, is_causal, scale):
    """torch's flash-attention backward alone, on the forward's O and log-sum-exp. The
    arguments are the ones torch's forward returns for dense inputs without dropout: no
    cumulative sequence lengths, and a seed and offset that no dropout reads."""
    seed = torch.empty(2, dtype=torch.uint64, device=q.device)
    offset = torch.empty((), dtype=torch.uint64, device=q.device)
    return torch.ops.aten._scaled_dot_product_flash_attention_backward(
        do, q, k, v, o, lse, None, None, q.shape[2], k.shape[2], 0.0, is_causal, seed, offset, scale=scale)


def attention_grads64(q, k, v, o, do, *, is_causal, scale):
    """Per block of query rows of attention_probs64: the float64 P, dP = dO V^T, dS = P (dP - D)
    for D_i = sum_j P_ij dP_ij, the K and V they use and the norm of dO_i O_i over the head dim.
    Yields (batch, head, kv_head, rows, P, dS, K, norm)."""
    group = q.shape[1] // k.shape[1]
    for b, h, rows, p, vh in attention_probs64(q, k, v, is_causal=is_causal, scale=scale):
        dor = do[b, h, rows].double()
        dp = dor @ vh.T
        ds = p * (dp - (p * dp).sum(dim=-1, keepdim=True))
        norm = (dor * o[b, h, rows].double()).norm(dim=-1, keepdim=True)
        yield b, h, h // group, rows, p, ds, k[b, h // group].double(), norm


def attention_bwd_ref64(q, k, v, o, do, lse, *, is_causal, scale):
    """dQ = scale dS K, dK = scale dS^T Q and dV = P^T dO in float64, from q, k, v and dO alone."""
    scale = q.shape[-1] ** -0.5 if scale is None else scale
    dq = torch.empty(q.shape, dtype=torch.float64, device=q.device)
    dk = torch.zeros(k.shape, dtype=torch.float64, device=q.device)
    dv = torch.zeros(k.shape, dtype=torch.float64, device=q.device)
    for b, h, kvh, rows, p, ds, kh, _ in attention_grads64(q, k, v, o, do, is_causal=is_causal, scale=scale):
        dq[b, h, rows] = scale * ds @ kh
        dk[b, kvh] += scale * ds.T @ q[b, h, rows].double()
        dv[b, kvh] += p.T @ do[b, h, rows].double()
    return dq, dk, dv


def attention_bwd_sum_size(q, k, v, o, do, lse, *, is_causal, scale):
    """Each gradient is a sum of products, as O is in the forward. A correct 16-bit kernel
    rounds every P_ij and dS_ij once to the input dtype, and takes D_i from the O it is given,
    which is off by about eps |O| per element: dS_ij moves by P_ij times eps ||dO_i O_i||. These
    roundings add up like a random walk, to the root sum of squares of the terms, except
    D_i's in dQ_i: it is the same for every key of the row, so it adds up as |sum_j P_ij K_j|.
    Below the dtype's smallest normal, rounding is no longer relative but in fixed steps, the
    smallest normal's ulp: a P or dS there may be off by as much as one at the smallest normal
    is. In fp16 (smallest normal 6.1e-5) that decides keys whose dS terms are all subnormal."""
    scale = q.shape[-1] ** -0.5 if scale is None else scale
    tiny = torch.finfo(q.dtype).tiny
    dq = torch.empty(q.shape, dtype=torch.float64, device=q.device)
    dk = torch.zeros(k.shape, dtype=torch.float64, device=q.device)
    dv = torch.zeros(k.shape, dtype=torch.float64, device=q.device)
    for b, h, kvh, rows, p, ds, kh, norm in attention_grads64(q, k, v, o, do, is_causal=is_causal, scale=scale):
        qr, dor = q[b, h, rows].double(), do[b, h, rows].double()
        # what rounding P and dS may move them by, in units of eps; a value that is exactly 0,
        # as P is where the causal mask hides a key, rounds exactly
        p_r, ds_r = (torch.where(x == 0, 0.0, x.abs().clamp_min(tiny)) for x in (p, ds))
        dq[b, h, rows] = scale * (ds_r * ds_r @ (kh * kh) + (norm * (p @ kh)) ** 2).sqrt()
        dk[b, kvh] += scale**2 * (ds_r * ds_r + (p * norm) ** 2).T @ (qr * qr)
        dv[b, kvh] += (p_r * p_r).T @ (dor * dor)
    return dq, dk.sqrt(), dv.sqrt()


def attention_bwd_nbytes(q, k, v, o, do, lse, *, is_causal, scale):
    # q, k, v, O, dO and the log-sum-exp read once and dQ, dK and dV written once: the least any
    # kernel can move
    return 4 * q.nbytes + 2 * (k.nbytes + v.nbytes) + lse.nbytes


def attention_bwd_flops(q, k, v, o, do, lse, *, is_causal, scale):
    """Five matmuls over the scored pairs: S = Q K^T again, dP = dO V^T, dV, dK and dQ."""
    return attention_flops(q, k, v, is_causal=is_causal, scale=scale) * 5 // 2

OPS = {
    "softmax_fwd": Op("softmax_fwd", softmax_fwd_builder, fwd_inputs, fwd_torch, fwd_torch_call, fwd_ref64,
                      nbytes=lambda X: 2 * X.nbytes, make_out=torch.empty_like, rule="max_scaled",
                      dev_cases=softmax_dev_cases, heldout_cases=heldout_cases, perf_cases=SOFTMAX_PERF_CASES),
    "softmax_bwd": Op("softmax_bwd", softmax_bwd_builder, bwd_inputs, bwd_torch, bwd_torch_call, bwd_ref64,
                      nbytes=lambda Y, dY: 3 * Y.nbytes, make_out=lambda Y, dY: torch.empty_like(Y),
                      rule="sum_scaled", dev_cases=dev_cases, heldout_cases=heldout_cases,
                      perf_cases=SOFTMAX_PERF_CASES, sum_size=bwd_sum_size),
    "layer_norm": norm("layer_norm", LAYER_NORM, layer_norm_torch, layer_norm_ref64, 2, layer_norm_sum_size),
    "rms_norm": norm("rms_norm", RMS_NORM, rms_norm_torch, rms_norm_ref64, 1, rms_norm_sum_size),
    "layer_norm_bwd": norm_bwd("layer_norm_bwd", layer_norm_bwd_builder, layer_norm_bwd_inputs, layer_norm_bwd_torch,
                               layer_norm_bwd_ref64, layer_norm_bwd_sum_size, 2),
    "rms_norm_bwd": norm_bwd("rms_norm_bwd", rms_norm_bwd_builder, rms_norm_bwd_inputs, rms_norm_bwd_torch,
                             rms_norm_bwd_ref64, rms_norm_bwd_sum_size, 1),
    **{name: reduction_bwd(name) for name in REDUCTION_BWD},
    "attention_fwd": Op("attention_fwd", attention_fwd_builder, make_attention_inputs, attention_torch,
                        attention_torch_call, attention_ref64, nbytes=attention_nbytes,
                        make_out=lambda q, k, v, **o: torch.empty_like(q),
                        rule="rss_scaled", dev_cases=attention_dev_cases, heldout_cases=attention_heldout_cases,
                        perf_cases=ATTENTION_PERF_CASES, sum_size=attention_sum_size, flops=attention_flops,
                        instruction=lambda q, k, v: MMA_F32ACC[q.dtype],
                        options=lambda case: {"is_causal": case.causal, "scale": case.scale},
                        torch_backend=attention_backend),
    "attention_bwd": Op("attention_bwd", attention_bwd_builder, attention_bwd_inputs, attention_bwd_torch,
                        attention_bwd_torch_call, attention_bwd_ref64, nbytes=attention_bwd_nbytes,
                        make_out=lambda q, k, v, o, do, lse, **opts: (torch.empty_like(q), torch.empty_like(k),
                                                                      torch.empty_like(v)),
                        rule=("rss_scaled",) * 3, dev_cases=attention_dev_cases, heldout_cases=attention_heldout_cases,
                        perf_cases=ATTENTION_PERF_CASES, sum_size=attention_bwd_sum_size, flops=attention_bwd_flops,
                        instruction=lambda q, k, v, o, do, lse: MMA_F32ACC[q.dtype],
                        options=lambda case: {"is_causal": case.causal, "scale": case.scale},
                        # the timed call is flash's backward, whatever the forward would dispatch to
                        torch_backend=lambda *xs, **opts: "flash_attention"),
} | {e.name: elementwise(e) for e in ELEMENTWISE_OPS} | {r.name: reduction(r) for r in REDUCTION_OPS}
