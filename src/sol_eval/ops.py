"""The ops the harness can check and time. Each says how to make inputs for a case,
how torch computes it in the kernel's call form and in its usual call, its float64
reference, the bytes it must move, how to allocate its output, which error rule it is
checked with, and its cases. An op with several outputs (max with its indices, layer_norm
with its saved statistics) has a tuple of outputs, references and rules, one per output."""

from collections.abc import Callable
from dataclasses import dataclass, replace
from math import prod

import torch

from sol_eval.cases import (DTYPES, MOVE_DTYPES, Case, ReductionCase, dev_cases, elementwise_dev_cases,
                            elementwise_heldout_cases, heldout_cases, make_input, make_reduction_input, make_tensor,
                            move_dev_cases, move_heldout_cases, norm_dev_cases, norm_heldout_cases, reduction_dev_cases,
                            reduction_heldout_cases, softmax_dev_cases)
from sol_kernels.copy import copy_builder
from sol_kernels.copy_ops import COPY_OPS, CopyOp
from sol_kernels.elementwise import elementwise_builder
from sol_kernels.elementwise_ops import ELEMENTWISE_OPS, ElementwiseOp
from sol_kernels.reduction import reduction_builder
from sol_kernels.reduction_ops import (LAYER_NORM, REDUCTION_OPS, RMS_NORM, ReductionOp, softmax_bwd_builder,
                                       softmax_fwd_builder)
from sol_kernels.scan import scan_builder
from sol_kernels.scan_ops import MASKED_SELECT, SCAN_OPS, ScanOp
from sol_kernels.scatter import embedding_backward_builder, scatter_reduce_builder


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
    instruction: str = "bf16_f32acc"
    # Keyword arguments of the call that are not tensors, such as a reduction's dim and
    # keepdim. They go to build, torch_fn, torch_call, ref64, sum_size, make_out and nbytes.
    options: Callable = lambda case: {}
    # torch's call to time, (*inputs, out=, **options) -> its result, where torch_call cannot be
    # captured in a graph: masked_select waits on the device to size its output.
    torch_timed: Callable | None = None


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
              rule="exact" if e.exact else "relative",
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



# Copies, indexing, scatters and scans. A case is a ReductionCase: the input's shape, dtype,
# layout and values, and the dim the op works along. Index tensors come from the case's
# generator. Along a dim of n elements an index has n // 2 + 1 entries, so that some places are
# named twice and some never.
def index_count(n: int) -> int:
    return n // 2 + 1 if n else 0


def with_dim(shape, dim, k) -> tuple:
    """shape with its size along dim set to k."""
    shape = list(shape)
    shape[dim] = k
    return tuple(shape)


def random_index(gen, shape, low, high):
    if high <= low:  # nothing to name: only an empty index is valid
        return torch.zeros(shape, dtype=torch.int64, device=gen.device)
    return torch.randint(low, high, shape, generator=gen, device=gen.device)


def another(case, gen, shape=None):
    """One more contiguous input like the case's, for the ops that take several."""
    return make_reduction_input(replace(case, shape=shape or case.shape, layout="contiguous"), gen)


def one_input(case, gen):
    return (make_reduction_input(case, gen),)


def cat_inputs(case, gen):
    n = case.shape[case.dim]
    return (make_reduction_input(case, gen), another(case, gen, with_dim(case.shape, case.dim, index_count(n))),
            another(case, gen, with_dim(case.shape, case.dim, 1)))


def stack_inputs(case, gen):
    return make_reduction_input(case, gen), another(case, gen), another(case, gen)


def expand_inputs(case, gen):
    return (make_reduction_input(replace(case, shape=with_dim(case.shape, case.dim, 1)), gen),)


def gather_inputs(case, gen, wrap=False):
    """x and an index of x's shape but index_count(n) along dim; with wrap, entries lie in
    [-2n, 2n), since take_along_dim takes every index modulo n."""
    x = make_reduction_input(case, gen)
    n = x.shape[case.dim]
    return x, random_index(gen, with_dim(x.shape, case.dim, index_count(n)), -2 * n if wrap else 0, 2 * n if wrap else n)


def index_select_inputs(case, gen):
    x = make_reduction_input(case, gen)
    n = x.shape[case.dim]
    return x, random_index(gen, (index_count(n),), 0, n)


def embedding_inputs(case, gen):
    """indices of shape (3, V // 2 + 1) into a weight of the case's shape (V, D)."""
    weight = make_reduction_input(case, gen)
    n = weight.shape[0]
    return random_index(gen, (3, index_count(n)), 0, n), weight


def scatter_inputs(case, gen):
    """x, an index that names no place twice, and src of the index's shape. Where two src
    elements land on one place, which one wins is undefined in torch."""
    x = make_reduction_input(case, gen)
    dim, n = case.dim % x.dim(), x.shape[case.dim]
    perm = torch.rand(x.shape, generator=gen, device=gen.device).argsort(dim)  # a permutation per line
    index = perm.narrow(dim, 0, index_count(n) if n else 0).contiguous()
    return x, index, another(case, gen, tuple(index.shape))


def dim_option(case):
    return {"dim": case.dim}


def no_options(case):
    return {}


def repeat_options(case):
    return {"repeats": (2,) + tuple(3 if d == case.dim % len(case.shape) else 1 for d in range(len(case.shape)))}


def flip_options(case):
    return {"dims": tuple(range(len(case.shape))) if case.dim is None else (case.dim,)}


def roll_options(case):
    if case.dim is None:
        return {"shifts": (prod(case.shape) // 3 + 1,), "dims": None}
    return {"shifts": (case.shape[case.dim] // 3 + 1,), "dims": (case.dim,)}


# per copy op: how to make its inputs for a case, and its options
COPY_INPUTS = {
    "contiguous": (one_input, no_options),
    "cat": (cat_inputs, dim_option),
    "stack": (stack_inputs, dim_option),
    "expand_copy": (expand_inputs, lambda case: {"size": case.shape}),
    "repeat": (one_input, repeat_options),
    "flip": (one_input, flip_options),
    "roll": (one_input, roll_options),
    "index_select": (index_select_inputs, dim_option),
    "gather": (gather_inputs, dim_option),
    "take_along_dim": (lambda case, gen: gather_inputs(case, gen, wrap=True), dim_option),
    "embedding": (embedding_inputs, no_options),
    "scatter": (scatter_inputs, dim_option),
}


def first_out(torch_call):
    """An empty output laid out as torch lays out its result, which for some ops keeps the
    input's strides."""
    def make_out(*xs, **o):
        t = as_tuple(torch_call(*(x.to("meta") for x in xs), **o))
        outs = tuple(torch.empty_strided(u.shape, u.stride(), dtype=u.dtype, device=xs[0].device) for u in t)
        return outs if len(outs) > 1 else outs[0]
    return make_out


def copy_result(torch_call):
    """torch in the kernels' call form: its result copied into out."""
    def torch_fn(*xs, out, **o):
        for y, t in zip(as_tuple(out), as_tuple(torch_call(*xs, **o))):
            y.copy_(t)
    return torch_fn


def in_float64(torch_call):
    def ref64(*xs, **o):
        return torch_call(*(x.double() if x.is_floating_point() else x for x in xs), **o)
    return ref64


def total_bytes(make_out):
    """Every input read once and every output written once."""
    def nbytes(*xs, **o):
        return sum(x.nbytes for x in xs) + sum(t.nbytes for t in as_tuple(make_out(*xs, **o)))
    return nbytes


def move(name, make_inputs, options, torch_call, build, rule, dtypes, perf_cases, *, nbytes=None, sum_size=None,
         make_out=None, torch_fn=None) -> Op:
    """The harness op for a copy, an indexing op, a scatter or a scan, checked on the cases
    torch takes: a flip of every dim but not a gather, and so on."""
    make_out = make_out or first_out(torch_call)

    def wanted(case):
        small = replace(case, shape=tuple(min(n, 3) for n in case.shape), layout="contiguous")
        try:
            torch_call(*make_inputs(small, torch.Generator()), **options(small))
        except (RuntimeError, IndexError, TypeError):
            return False
        return True

    return Op(name, build, make_inputs, torch_fn or copy_result(torch_call), torch_call, in_float64(torch_call),
              nbytes=nbytes or total_bytes(make_out), make_out=make_out, rule=rule,
              dev_cases=lambda: [c for c in move_dev_cases(dtypes) if wanted(c)],
              heldout_cases=lambda: [c for c in move_heldout_cases(dtypes) if wanted(c)],
              perf_cases=perf_cases, sum_size=sum_size, options=options)


# bf16 at 2^27 elements, along the last dim and the first, and a transposed input
COPY_PERF_CASES = [ReductionCase((2**14, 2**13), -1, torch.bfloat16), ReductionCase((2**14, 2**13), 0, torch.bfloat16),
                   ReductionCase((2**13, 2**14), -1, torch.bfloat16, layout="transposed")]
GATHERS = ("index_select", "gather", "take_along_dim", "embedding")


def copy_op(c: CopyOp) -> Op:
    make_inputs, options = COPY_INPUTS[c.name]
    make_out = first_out(c.torch_call)

    def build(*xs, **o):
        out = make_out(*(x.to("meta") for x in xs), **o)
        return copy_builder(c.pieces(*xs, out, **o), *xs, out)

    def gather_bytes(*xs, **o):
        """The index and the output, and of the input at most every element and at most one per
        output element."""
        x, index = (xs[1], xs[0]) if c.name == "embedding" else xs[:2]
        out = make_out(*xs, **o)
        return index.nbytes + out.nbytes + min(x.nbytes, out.nbytes)

    perf = COPY_PERF_CASES
    if c.name == "repeat":  # its output is six times its input
        perf = [ReductionCase((2**12, 2**12), -1, torch.bfloat16)]
    elif c.name == "embedding":
        perf = [ReductionCase((2**17, 2**10), None, torch.bfloat16)]
    return move(c.name, make_inputs, options, c.torch_call, build, "exact", MOVE_DTYPES, perf,
                nbytes=gather_bytes if c.name in GATHERS else None, make_out=make_out)



# The size of the terms each float output of a scan depends on, as for the reductions. None of
# them grows with the count of elements so far, since a correct float32 algorithm's error does not
# (rule 7 of docs/precision.md): a cumsum carries a float32 sum's error of the terms so far, a
# cumprod a float32 rounding of itself, as the kernel carries each product's rounding error, and a
# logcumsumexp m + log(s), for the running max m and a sum s of positive terms, a float32 rounding
# of the larger of 1 and |m|: log(s) is rounded at the size of |m - result|, so where the result
# passes through 0 below a max of -8, a scale of 1 failed a correct float32 kernel.
# A bound that grew with the count let a stretch's carry kept in 16 bits pass on long lines.
SCAN_SUM_SIZES = {
    "cumsum": lambda x, dim: x.abs().cumsum(dim),
    "cumprod": lambda x, dim: x.cumprod(dim).abs(),
    "logcumsumexp": lambda x, dim: x.cummax(dim).values.abs().clamp_min(1),
}
# bf16 at 2^27 elements: rows, a few very long rows (the split path), columns, and one line
SCAN_PERF_CASES = [ReductionCase((2**15, 2**12), -1, torch.bfloat16), ReductionCase((2**4, 2**23), -1, torch.bfloat16),
                   ReductionCase((2**12, 2**15), 0, torch.bfloat16), ReductionCase((2**27,), 0, torch.bfloat16)]


def scan(op: ScanOp) -> Op:
    make_out = first_out(op.torch_call)

    def build(x, dim):
        return scan_builder(op, x, dim=dim, outs_like=as_tuple(make_out(x.to("meta"), dim=dim)))

    def sum_size(x, dim):
        return SCAN_SUM_SIZES[op.name](x.double(), dim)

    rule = "sum_scaled" if op.name in SCAN_SUM_SIZES else ("exact",) * len(as_tuple(make_out(torch.empty(2), dim=0)))
    return move(op.name, one_input, dim_option, op.torch_call, build, rule, DTYPES, SCAN_PERF_CASES,
                sum_size=sum_size if op.name in SCAN_SUM_SIZES else None, make_out=make_out)


def masked_select_inputs(case, gen):
    """x and a mask with exactly half its elements set, so that the output's size is the same
    for every seed, as the graph replay needs."""
    x = make_reduction_input(case, gen)
    mask = torch.zeros(x.numel(), dtype=torch.bool, device=gen.device)
    mask[torch.randperm(x.numel(), generator=gen, device=gen.device)[:x.numel() // 2]] = True
    return x, mask.view(x.shape)


def masked_select_out(x, mask):  # its size depends on the mask, so meta tensors cannot give it
    return torch.empty(int(mask.broadcast_to(x.shape).sum()), dtype=x.dtype, device=x.device)


def masked_select_timed(x, mask, *, out):
    """torch's masked_select with the output's size known, as the kernel has it: the harness
    counts the mask on the host before either is timed, so neither waits on the device."""
    where = torch.nonzero_static(mask.broadcast_to(x.shape).reshape(-1), size=out.numel())[:, 0]
    return torch.index_select(x.reshape(-1), 0, where)


MASKED_SELECT_OP = replace(move(
    "masked_select", masked_select_inputs, lambda case: {}, MASKED_SELECT.torch_call,
    lambda x, mask: scan_builder(MASKED_SELECT, x, mask, dim=None, outs_like=(masked_select_out(x, mask),)),
    "exact", MOVE_DTYPES, [ReductionCase((2**14, 2**13), None, torch.bfloat16)], make_out=masked_select_out),
    torch_timed=masked_select_timed)


# Scatter reductions. torch's CUDA scatter_add on bf16 and fp16 adds in that dtype, which rule 2
# of docs/precision.md fails, so torch's result in the check is its float32 result rounded to
# the input's dtype. The timed torch call is torch's own at the input's dtype.
def in_float32(torch_call):
    def torch_fn(*xs, out, **o):
        out.copy_(torch_call(*(x.float() if x.is_floating_point() else x for x in xs), **o))
    return torch_fn


def scatter_sum_size(x, index, src, dim, reduce, include_self):
    """A sum carries a float32 sum's error of its terms, and a mean that divided by the count;
    a product of k factors up to (k - 1) / 2 float32 ulps of itself, as cumprod's."""
    x, src = x.double(), src.double()
    ones = torch.ones_like(src)
    count = torch.zeros_like(x).scatter_add(dim, index, ones) + int(include_self)
    if reduce == "prod":
        r = torch.scatter_reduce(x, dim, index, src, "prod", include_self=include_self)
        return (count - 1).clamp_min(0) / 2 * r.abs()
    size = torch.zeros_like(x).scatter_add(dim, index, src.abs())
    if include_self:  # not x.abs() * include_self, which is NaN where x is inf
        size = size + x.abs()
    return size / count.clamp_min(1) if reduce == "mean" else size


def scatter_reduce_inputs(case, gen):
    """x, an index that names some places several times and some never, and src."""
    x, index = gather_inputs(case, gen)
    return x, index, another(case, gen, tuple(index.shape))


def scatter_reduce_op(name, reduce, include_self) -> Op:
    def torch_call(x, index, src, dim):
        if name == "scatter_add":
            return torch.scatter_add(x, dim, index, src)
        return torch.scatter_reduce(x, dim, index, src, reduce, include_self=include_self)

    def build(x, index, src, dim):
        return scatter_reduce_builder(x, index, src, dim=dim, reduce=reduce, include_self=include_self)

    def sum_size(x, index, src, dim):
        return scatter_sum_size(x, index, src, dim, reduce, include_self)

    exact = reduce in ("amax", "amin")
    return move(name, scatter_reduce_inputs, dim_option, torch_call, build, "exact" if exact else "sum_scaled", DTYPES,
                COPY_PERF_CASES[:2], sum_size=None if exact else sum_size, torch_fn=None if exact else in_float32(torch_call))


# scatter_add is scatter_reduce's sum with self included
SCATTER_OPS = [scatter_reduce_op("scatter_add", "sum", True), scatter_reduce_op("scatter_reduce_sum_exclude_self", "sum", False)] + [
    scatter_reduce_op(f"scatter_reduce_{reduce}" + ("" if include_self else "_exclude_self"), reduce, include_self)
    for reduce in ("prod", "mean", "amax", "amin") for include_self in (True, False)]


def num_weights(grad) -> int:
    return index_count(prod(grad.shape[:-1]))


def embedding_backward_inputs(case, gen):
    """The output's gradient, of the case's shape (..., D), and an index per row of it into
    V = rows // 2 + 1 weight rows."""
    grad = make_reduction_input(case, gen)
    return grad, random_index(gen, tuple(grad.shape[:-1]), 0, num_weights(grad))


def embedding_backward(grad, indices):
    if grad.shape[-1] == 0:  # torch's CUDA kernel faults with an illegal address on rows of no elements
        return grad.new_zeros(num_weights(grad), 0)
    return torch.ops.aten.embedding_dense_backward(grad, indices, num_weights(grad), -1, False)


def embedding_backward_size(grad, indices):
    D = grad.shape[-1]
    return torch.zeros(num_weights(grad), D, dtype=torch.float64, device=grad.device).index_add(
        0, indices.flatten(), grad.double().abs().reshape(indices.numel(), D))


EMBEDDING_BACKWARD_OP = move(
    "embedding_backward", embedding_backward_inputs, no_options, embedding_backward,
    lambda grad, indices: embedding_backward_builder(grad, indices, num_weights(grad)), "sum_scaled", DTYPES,
    [ReductionCase((2**17, 2**10), None, torch.bfloat16)], sum_size=embedding_backward_size,
    torch_fn=in_float32(embedding_backward))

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
} | {e.name: elementwise(e) for e in ELEMENTWISE_OPS} | {r.name: reduction(r) for r in REDUCTION_OPS} | {
    c.name: copy_op(c) for c in COPY_OPS} | {o.name: scan(o) for o in SCAN_OPS} | {o.name: o for o in SCATTER_OPS} | {
    "masked_select": MASKED_SELECT_OP, "embedding_backward": EMBEDDING_BACKWARD_OP}
