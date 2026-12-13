"""Fused ops that torch runs as several kernels, written as data for the existing builders.

- swiglu and geglu, forward and backward: elementwise_builder on the two halves of the input.
- cross_entropy forward: a reduction over each row of logits (running max, sum of exp, the
  target's logit and the row's sum for label smoothing), then a reduction over the rows. The
  backward is elementwise, from the logits and each row's saved log-sum-exp, so the
  probabilities are never stored.
- add_rms_norm and add_layer_norm forward: reduction_builder's fused path over x + residual,
  writing the sum and the normalised output. Backward: a fused row pass for the input's
  gradient, and a reduction over the rows for the weight's and bias's.

RoPE and the AdamW step have their own kernels (rope.py, adamw.py). sol_eval/fused.py turns
these into ops the harness checks and times.
"""

import os
from functools import lru_cache

import cutlass.cute as cute
import torch
from cutlass import Float32

from sol_kernels import elementwise_ops
from sol_kernels.elementwise import CUTE_DTYPES, elementwise_builder
from sol_kernels.reduction import WINDOW_UPDATES, reduction_builder
from sol_kernels.reduction_ops import (LAYER_NORM, RMS_NORM, ReductionOp, fmax, lse_combine, lse_update, select,
                                       welford_sum_combine, welford_sum_update)

GELU_BETA = 0.7978845608028654  # sqrt(2 / pi)
GELU_KAPPA = 0.044715


def meta(shape, dtype):
    return torch.empty(shape, dtype=dtype, device="meta")


def halves(x):
    """The two halves of the last dim, as x.chunk(2, -1) gives them."""
    h = x.shape[-1] // 2
    return x[..., :h], x[..., h:]


# ---- swiglu and geglu: act(a) * b, for a and b the halves of x ----

# Each activation and its derivative, in float32. torch's gelu and gelu_tanh take 1 + erf(z)
# and 1 + tanh(u), which cancel for negative a and leave few correct bits of a small gelu(a);
# a * b can scale that back up to the output's range. For a 16-bit output the forward uses
# erfc and the logistic form 1 + tanh(u) = 2 / (1 + exp(-2u)), which don't cancel. For a
# float32 output it takes torch's form, as elementwise_ops does: erfc and exp carry about
# 2 ulp of their own, more than torch's error on most elements, and torch's form gives
# torch's result there.
def silu(a):
    return a / (1.0 + cute.math.exp(-a))


def silu_grad(a):
    s = 1.0 / (1.0 + cute.math.exp(-a))
    return s * (1.0 + a * (1.0 - s))


def gelu(a):
    return 0.5 * a * cute.math.erfc(a * -0.7071067811865476)


def gelu_grad(a):
    cdf = 0.5 * cute.math.erfc(a * -0.7071067811865476)
    pdf = cute.math.exp(a * a * -0.5) * 0.3989422804014327  # 1 / sqrt(2 pi)
    return cdf + a * pdf


def gelu_tanh(a):
    u = GELU_BETA * (a + GELU_KAPPA * a * a * a)
    return a / (1.0 + cute.math.exp(-2.0 * u))  # a (1 + tanh(u)) / 2


def gelu_tanh_grad(a):
    u = GELU_BETA * (a + GELU_KAPPA * a * a * a)
    s = 1.0 / (1.0 + cute.math.exp(-2.0 * u))  # (1 + tanh(u)) / 2
    s_minus = 1.0 / (1.0 + cute.math.exp(2.0 * u))  # (1 - tanh(u)) / 2
    return s + 2.0 * a * s * s_minus * GELU_BETA * (1.0 + 3.0 * GELU_KAPPA * a * a)


# per activation: the forward for a float32 output, for a 16-bit output, and the derivative
ACTIVATIONS = {"silu": (silu, silu, silu_grad), "gelu": (elementwise_ops.gelu, gelu, gelu_grad),
               "gelu_tanh": (elementwise_ops.gelu_tanh, gelu_tanh, gelu_tanh_grad)}


@lru_cache(maxsize=None)
def glu_functions(act: str, dtype: torch.dtype):
    """f(a, b) = act(a) * b and its backward f(dy, a, b) -> (da, db), as elementwise functions,
    for x of dtype."""
    fn32, fn16, grad = ACTIVATIONS[act]
    fn = fn32 if dtype == torch.float32 else fn16

    def forward(a, b):
        return fn(a) * b

    def backward(dy, a, b):
        return dy * b * grad(a), dy * fn(a)

    return forward, backward


def glu_fwd_builder(x: torch.Tensor, act: str):
    """act(a) * b for a, b = x.chunk(2, -1)."""
    forward, _ = glu_functions(act, x.dtype)
    a, b = halves(x)
    kernel = elementwise_builder(forward, a, b, out_like=meta(a.shape, x.dtype), common_dtype=x.dtype)

    def fn(x, *, out):
        return kernel(*halves(x), out=out)

    return fn


def glu_bwd_builder(dy: torch.Tensor, x: torch.Tensor, act: str):
    """The gradient of act(a) * b with respect to x, from the output's gradient dy: one pass
    that writes both halves."""
    _, backward = glu_functions(act, x.dtype)
    kernel = elementwise_builder(backward, dy, *halves(x), out_like=halves(meta(x.shape, x.dtype)), common_dtype=x.dtype)

    def fn(dy, x, *, out):
        kernel(dy, *halves(x), out=halves(out))
        return out

    return fn


# ---- cross-entropy over the last dim of logits x [N, V], with an int64 target [N] ----

# One row's state: the running max and sum of exp(x - max), the target's logit, the row's sum
# for label smoothing, and the target. Every element of a row carries the row's target, so
# the max over them is the target; the one element whose column equals it gives its logit.
def ce_update(s, xs, i):
    x, target = xs
    m, e = lse_update(s[:2], (x,), i)
    return m, e, select(Float32(i) == target, x, s[2]), s[3] + x, fmax(s[4], target)


def ce_combine(a, b):
    return *lse_combine(a[:2], b[:2]), a[2] + b[2], a[3] + b[3], fmax(a[4], b[4])


def ce_finish(s, n, params):
    """The row's loss (0 where the target is ignore_index), its log-sum-exp, and whether it
    counts. With label smoothing eps, torch's loss is (1 - eps) * nll + eps * mean(-log p)."""
    ignore_index, smoothing = params
    lse = s[0] + cute.math.log(s[1])
    # without smoothing, the row's sum takes no part: 0 times an infinite sum would be NaN
    smooth = select(smoothing == 0.0, 0.0, smoothing * (s[3] / n))
    loss = lse - (1.0 - smoothing) * s[2] - smooth
    ignored = s[4] == ignore_index
    return select(ignored, 0.0, loss), lse, select(ignored, 0.0, 1.0)


# Experiment: without label smoothing the row's sum is never used, so this op drops it (one
# part of the state fewer, one add fewer per element). ce_finish reads s[3] only when smoothing.
def ce_update_ns(s, xs, i):
    x, target = xs
    m, e = lse_update(s[:2], (x,), i)
    return m, e, select(Float32(i) == target, x, s[2]), fmax(s[3], target)


def ce_combine_ns(a, b):
    return *lse_combine(a[:2], b[:2]), a[2] + b[2], fmax(a[3], b[3])


def ce_finish_ns(s, n, params):
    return ce_finish((s[0], s[1], s[2], Float32(0.0), s[3]), n, params)


CE_ROWS_NS = ReductionOp("cross_entropy_rows_ns", (Float32,) * 4,
                         lambda: (Float32(-float("inf")), Float32(0.0), Float32(0.0), Float32(-float("inf"))),
                         ce_update_ns, ce_combine_ns, ce_finish_ns, None, reduce_inputs=2)
NO_SMOOTHING_OP = os.environ.get("SOL_EXP_NO_SMOOTHING") == "1"  # experiment switch


FAST = os.environ.get("SOL_EXP_FAST") == "1"  # experiment: exp as ex2.approx, max without NaN checks
LOG2E = 1.4426950408889634


def wexp(v):
    """exp for the window update: libdevice's accurate expf, or with FAST one multiply and
    ex2.approx (relative error about 2^-22), as Triton's tl.exp does."""
    if FAST:
        return cute.math.exp2(v * LOG2E, approx=True, ftz=True)
    return cute.math.exp(v)


def wmax(a, b):
    """With FAST, a max that may drop a NaN: the window's NaN still reaches the sum through
    exp(NaN - m), so the row's result is NaN either way."""
    if FAST:
        return cute.math.max(Float32(a), Float32(b), ftz=True)
    return fmax(a, b)


def ce_window_ns(s, xs, i0):
    """CE_ROWS_NS's state with a whole window folded in: the window's max first, so the old sum
    is rescaled once per window and each element costs one exp. i0 is the first column."""
    x, t = xs[0], xs[1][0]  # every element of a window carries the row's target
    wm = x[0]
    for v in x[1:]:
        wm = wmax(wm, v)
    m = fmax(s[0], wm)
    e = select(s[0] == m, s[1], s[1] * wexp(s[0] - m))  # also when both are -inf or inf
    for v in x:
        e = e + select(v == m, 1.0, wexp(v - m))
    d = t - Float32(i0)  # the target's place in the window, if it is there
    tl = s[2]
    for j, v in enumerate(x):
        tl = select(d == float(j), v, tl)
    return m, e, tl, fmax(s[3], t)


def ce_window_ns_fast(s, xs, i0):
    return ce_window_ns(s, xs, i0)


# reduction.py calls the picker when it builds, so FAST on and off are separate compiled kernels
WINDOW_UPDATES["cross_entropy_rows_ns"] = lambda: ce_window_ns_fast if FAST else ce_window_ns

def ce_window(s, xs, i0):
    """CE_ROWS's state (with the label-smoothing sum) with a whole window folded in: as
    ce_window_ns, plus the window's sum of logits added to s[3]."""
    m, e, tl, t = ce_window_ns((s[0], s[1], s[2], s[4]), xs, i0)
    w = xs[0][0]
    for v in xs[0][1:]:
        w = w + v
    return m, e, tl, s[3] + w, t


def ce_window_fast(s, xs, i0):
    return ce_window(s, xs, i0)


WINDOW_UPDATES["cross_entropy_rows"] = lambda: ce_window_fast if FAST else ce_window

CE_ROWS = ReductionOp("cross_entropy_rows", (Float32,) * 5,
                      lambda: (Float32(-float("inf")), Float32(0.0), Float32(0.0), Float32(0.0), Float32(-float("inf"))),
                      ce_update, ce_combine, ce_finish, None, reduce_inputs=2)
# the rows' losses and counts: the mean or the sum, and the count, which is torch's total_weight
CE_BATCH = ReductionOp("cross_entropy_batch", (Float32, Float32), lambda: (Float32(0.0), Float32(0.0)),
                       lambda s, xs, i: (s[0] + xs[0], s[1] + xs[1]), lambda a, b: (a[0] + b[0], a[1] + b[1]),
                       lambda s, n, p: (select(p[0] != 0.0, s[0] / s[1], s[0]), s[1]), None, reduce_inputs=2)


def check_targets(x, target, ignore_index):
    """torch raises on a target outside [0, V) that is not ignore_index, where the kernels
    would give a loss of lse. They compare a target with the column in float32, which is exact
    below 2^24 columns. The targets are checked when the kernel is built."""
    assert x.shape[1] < 2**24, f"{x.shape[1]} classes: the kernels compare columns in float32"
    in_range = (target == ignore_index) | ((target >= 0) & (target < x.shape[1]))
    assert in_range.all(), "a target is outside [0, V) and is not ignore_index"


def cross_entropy_fwd_builder(x: torch.Tensor, target: torch.Tensor, *, reduction: str, ignore_index: int,
                              label_smoothing: float):
    """The loss, each row's log-sum-exp in float32 (what the backward reads) and the count of
    rows not ignored, as nll_loss's total_weight."""
    check_targets(x, target, ignore_index)
    n = x.shape[0]
    rows_op = CE_ROWS_NS if NO_SMOOTHING_OP and label_smoothing == 0 else CE_ROWS
    rows = reduction_builder(rows_op, x, target[:, None], dims=(1,),
                             outs_like=(meta(n, torch.float32),) * 3, params=(ignore_index, label_smoothing))
    loss_rows, valid = (torch.empty(n, dtype=torch.float32, device=x.device) for _ in range(2))
    batch = reduction_builder(CE_BATCH, loss_rows, valid, dims=(0,),
                              outs_like=(meta((), x.dtype), meta((), torch.float32)), params=(reduction == "mean",))

    def fn(x, target, *, out):
        loss, lse, total_weight = out
        rows(x, target[:, None], out=(loss_rows, lse, valid))
        batch(loss_rows, valid, out=(loss, total_weight))
        return out

    return fn


@lru_cache(maxsize=None)
def ce_bwd_function(mean: bool, ignore_index: int, label_smoothing: float):
    """dx = g' (exp(x - lse) - (1 - eps) [j == t] - eps / V), with g' the loss's gradient
    over the count for a mean. On a row whose target is ignored it is 0 times exp(x - lse), as
    in torch's log_softmax backward with a zero gradient: NaN where x - lse is."""
    hit = 1.0 - label_smoothing

    def f(x, target, lse, col, g, total_weight, smooth):
        scale = g / total_weight if mean else g
        p = cute.math.exp(x - lse)
        d = p - select(col == target, hit, 0.0) - smooth
        return select(target == float(ignore_index), 0.0 * p, scale * d)

    return f


def cross_entropy_bwd_builder(x, target, lse, total_weight, g, *, reduction: str, ignore_index: int,
                              label_smoothing: float):
    """The logits' gradient from the forward's saved log-sum-exp and count. The column index
    and eps / V come in as tensors, so cases of every vocabulary share one compile."""
    check_targets(x, target, ignore_index)
    v = x.shape[1]
    cols = torch.arange(v, dtype=torch.float32, device=x.device)
    smooth = torch.tensor(label_smoothing / v, dtype=torch.float32, device=x.device)
    f = ce_bwd_function(reduction == "mean", ignore_index, label_smoothing)
    kernel = elementwise_builder(f, x, target[:, None], lse[:, None], cols, g, total_weight, smooth,
                                 out_like=meta(x.shape, x.dtype), common_dtype=torch.float32)

    def fn(x, target, lse, total_weight, g, *, out):
        return kernel(x, target[:, None], lse[:, None], cols, g, total_weight, smooth, out=out)

    return fn


# ---- residual add, then rms_norm or layer_norm over the last dim ----

@lru_cache(maxsize=None)
def add_norm_op(kind: str, dtype: torch.dtype) -> ReductionOp:
    """The norm of s = x + residual, with s rounded to the inputs' dtype as torch's add rounds
    it, so the sum written matches torch's and the norm is of that sum. The inputs are
    (x, residual, weight) for rms and (x, residual, weight, bias) for layer; the outputs are
    (s, out) and then the norm's saved statistics."""
    t = CUTE_DTYPES[dtype]

    def summed(xs):
        return (xs[0] + xs[1]).to(t).to(Float32)

    if kind == "rms":
        return ReductionOp("add_rms_norm", RMS_NORM.state, RMS_NORM.init, lambda s, xs, i: (s[0] + summed(xs) * summed(xs),),
                           RMS_NORM.combine, RMS_NORM.finish, None, reduce_inputs=2, full_outputs=2,
                           epilogue=lambda xs, v, p: (summed(xs), summed(xs) * v[0] * xs[2]))
    return ReductionOp("add_layer_norm", LAYER_NORM.state, LAYER_NORM.init,
                       lambda s, xs, i: welford_sum_update(s, (summed(xs),), i), welford_sum_combine, LAYER_NORM.finish,
                       None, reduce_inputs=2, full_outputs=2,
                       epilogue=lambda xs, v, p: (summed(xs), (summed(xs) - v[0]) * v[1] * xs[2] + xs[3]))


def add_norm_fwd_builder(kind: str, x, residual, *params, eps: float):
    n_stats = 1 if kind == "rms" else 2
    stats = meta(x.shape[:-1] + (1,), torch.float32)
    return reduction_builder(add_norm_op(kind, x.dtype), x, residual, *params, dims=(x.dim() - 1,),
                             outs_like=(meta(x.shape, x.dtype),) * 2 + (stats,) * n_stats, params=(eps,))


# The input's gradient. With r the saved rstd, mu the saved mean, v0 = mean(w dy) and
# v1 = mean(w dy s) over the row:
#   rms:   dx = r (w dy - s r^2 v1) + ds
#   layer: dx = r (w dy - v0 - (s - mu) r^2 (v1 - mu v0)) + ds
# where ds is the gradient that reaches the sum through the residual stream. torch's layer
# norm backward takes the same two sums.
def add_rms_norm_dx(xs, v, p):
    dy, s, w, ds, r = xs
    return r * (w * dy - s * r * r * v[1]) + ds


def add_layer_norm_dx(xs, v, p):
    dy, s, w, ds, mu, r = xs
    return r * (w * dy - v[0] - (s - mu) * r * r * (v[1] - mu * v[0])) + ds


ADD_NORM_DX = {
    kind: ReductionOp(f"add_{kind}_norm_dx", (Float32, Float32), lambda: (Float32(0.0), Float32(0.0)),
                      lambda s, xs, i: (s[0] + xs[2] * xs[0], s[1] + xs[2] * xs[0] * xs[1]),
                      lambda a, b: (a[0] + b[0], a[1] + b[1]), lambda s, n, p: (s[0] / n, s[1] / n), None,
                      reduce_inputs=3, epilogue=epilogue)
    for kind, epilogue in (("rms", add_rms_norm_dx), ("layer", add_layer_norm_dx))
}
# the weight's gradient sum(dy (s - mu) r) and the bias's sum(dy) over the rows; rms has no mu
ADD_NORM_DW = {
    "rms": ReductionOp("add_rms_norm_dw", (Float32,), lambda: (Float32(0.0),),
                       lambda s, xs, i: (s[0] + xs[0] * xs[1] * xs[2],), lambda a, b: (a[0] + b[0],),
                       lambda s, n, p: s, None, reduce_inputs=3),
    "layer": ReductionOp("add_layer_norm_dw", (Float32, Float32), lambda: (Float32(0.0), Float32(0.0)),
                         lambda s, xs, i: (s[0] + xs[0] * (xs[1] - xs[2]) * xs[3], s[1] + xs[0]),
                         lambda a, b: (a[0] + b[0], a[1] + b[1]), lambda s, n, p: s, None, reduce_inputs=4),
}


def add_norm_bwd_builder(kind: str, dy, ds, s, w, *stats):
    """The gradients of (s, out) = add_norm(x, residual) for the inputs dy (out's gradient) and
    ds (the sum's), from the saved sum s and statistics: the gradient of x (which is also the
    residual's), then the weight's, then for layer the bias's. stats is (rstd,) for rms and
    (mean, rstd) for layer, each with a trailing dim of 1."""
    rows = tuple(range(s.dim() - 1))
    dx = reduction_builder(ADD_NORM_DX[kind], dy, s, w, ds, *stats, dims=(s.dim() - 1,), outs_like=(meta(s.shape, s.dtype),))
    dw = reduction_builder(ADD_NORM_DW[kind], dy, s, *stats, dims=rows,
                           outs_like=(meta(w.shape, w.dtype),) * len(ADD_NORM_DW[kind].state))

    def fn(dy, ds, s, w, *stats, out):
        dx(dy, s, w, ds, *stats, out=out[:1])
        dw(dy, s, *stats, out=out[1:])
        return out

    return fn
