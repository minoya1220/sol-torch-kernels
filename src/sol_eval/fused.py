"""The fused ops (sol_kernels/fused_ops.py, rope.py, adamw.py) as harness ops.

Each one fuses what torch runs as several kernels. The reference is the unfused torch ops in
float64, torch's result is its usual unfused call at the input's dtype, and the bytes are
those the fused op must move: each input read once and each output written once. A backward
is timed against torch's backward from the tensors torch's own forward saves
(Op.torch_inputs), made untimed.

Where an output is a few rounded steps of its own inputs, it is measured against itself
("relative"). Where it adds or subtracts terms that may cancel, it is measured against the
size of those terms ("sum_scaled", rule 3 of docs/precision.md); each *_size function below
says which terms the kernel rounds.
"""

import random
from dataclasses import dataclass, replace
from math import prod

import torch
import torch.nn.functional as F
from torch.optim.adamw import adamw as adamw_step

from sol_eval.cases import DTYPES, Case, dev_cases, heldout_cases, heldout_seed, make_tensor
from sol_eval.ops import NORM_EPS, NORM_PERF_CASES, Op, layer_norm_sum_size, rms_norm_sum_size
from sol_kernels.adamw import adamw_builder
from sol_kernels.fused_ops import (add_norm_bwd_builder, add_norm_fwd_builder, cross_entropy_bwd_builder,
                                   cross_entropy_fwd_builder, glu_bwd_builder, glu_fwd_builder, halves)
from sol_kernels.rope import rope_builder

aten = torch.ops.aten
EPS32 = torch.finfo(torch.float32).eps


@dataclass(frozen=True)
class FusedCase:
    """A case of an op whose inputs are not one (rows, cols) tensor: its shape (what each op
    makes of it is in its make_inputs), dtype, kinds of values, layout and keyword options."""
    shape: tuple
    dtype: torch.dtype
    values: str = "normal"
    layout: str = "contiguous"
    options: tuple = ()  # (name, value) pairs
    seed: int = 0

    def __str__(self):
        name = "x".join(map(str, self.shape)) + f"-{str(self.dtype).removeprefix('torch.')}-{self.layout}-{self.values}"
        return name + "".join(f"-{k}={v}" for k, v in self.options)


def case_options(case):
    return dict(case.options)


def tensor(shape, dtype, gen, values="normal", offset=0):
    """make_tensor's values in any shape."""
    shape = tuple(shape)
    return make_tensor(Case(prod(shape[:-1]), shape[-1], dtype, offset, values), gen).view(shape)


def heldout_rng(name):
    return random.Random(heldout_seed() + f"-fused-{name}")


def copy_into(out, results):
    for y, t in zip(out, results):
        y.copy_(t)


def outputs_like(results, device):
    return tuple(torch.empty_strided(t.shape, t.stride(), dtype=t.dtype, device=device) for t in results)


def nbytes(*tensors):
    return sum(t.nbytes for t in tensors)


# ---- swiglu and geglu: act(a) * b for a, b = x.chunk(2, -1) ----
# A case is the output's (rows, cols); x is (rows, 2 cols).

TORCH_ACTIVATIONS = {"silu": F.silu, "gelu": F.gelu, "gelu_tanh": lambda a: F.gelu(a, approximate="tanh")}
# The forward's float64 references. F.gelu takes 1 + erf(z) and 1 + tanh(u) in float64 too,
# which give 0 for a below about -8 (-7 for gelu_tanh), though gelu(a) times a large b is
# in float32's range.
REF_ACTIVATIONS = {"silu": F.silu, "gelu": lambda a: 0.5 * a * torch.special.erfc(a / -2**0.5),
                   "gelu_tanh": lambda a: a * torch.sigmoid(2 * 0.7978845608028654 * (a + 0.044715 * a**3))}


def glu_ops(name, act):
    torch_act = TORCH_ACTIVATIONS[act]

    def x_of(case, gen):
        return make_tensor(replace(case, cols=2 * case.cols), gen)

    def fwd_call(x):
        a, b = x.chunk(2, -1)
        return torch_act(a) * b

    def fwd_torch(x, *, out):
        a, b = x.chunk(2, -1)
        return torch.mul(torch_act(a), b, out=out)

    def fwd_ref64(x):
        a, b = x.double().chunk(2, -1)
        return REF_ACTIVATIONS[act](a) * b

    def act_grad(dz, a):  # torch's backward kernel for act
        if act == "silu":
            return aten.silu_backward(dz, a)
        return aten.gelu_backward(dz, a, approximate="tanh" if act == "gelu_tanh" else "none")

    def bwd_call(dy, x, act_a):  # what autograd runs, from the act(a) its forward saved
        a, b = x.chunk(2, -1)
        return torch.cat([act_grad(dy * b, a), dy * act_a], -1)

    def bwd_torch_inputs(dy, x):
        return dy, x, torch_act(halves(x)[0])

    def bwd_ref64(dy, x):
        x = x.double().requires_grad_()
        fwd_call(x).backward(dy.double())
        return x.grad

    def bwd_sum_size(dy, x):
        dy, (a, b) = dy.double(), halves(x.double())
        return torch.cat([(dy * b).abs() * act_grad_size(act, a), dy.abs() * act_size(act, a)], -1).nan_to_num(0, 0, 0)

    perf = [Case(2**27 // (2 * h), h, torch.bfloat16) for h in (4096, 11008, 14336)]
    fwd = Op(f"{name}_fwd", lambda x: glu_fwd_builder(x, act), lambda case, gen: (x_of(case, gen),), fwd_torch, fwd_call,
             fwd_ref64, nbytes=lambda x: x.nbytes * 3 // 2,
             make_out=lambda x: torch.empty_like(halves(x)[0], memory_format=torch.contiguous_format), rule="relative",
             dev_cases=dev_cases, heldout_cases=heldout_cases, perf_cases=perf)
    bwd = Op(f"{name}_bwd", lambda dy, x: glu_bwd_builder(dy, x, act),
             lambda case, gen: (make_tensor(replace(case, values="normal", offset=0), gen), x_of(case, gen)),
             lambda dy, x, *, out: out.copy_(bwd_call(*bwd_torch_inputs(dy, x))), bwd_call, bwd_ref64,
             nbytes=lambda dy, x: dy.nbytes + 2 * x.nbytes, make_out=lambda dy, x: torch.empty_like(x), rule="sum_scaled",
             dev_cases=dev_cases, heldout_cases=heldout_cases, perf_cases=perf, sum_size=bwd_sum_size,
             torch_inputs=bwd_torch_inputs)
    return fwd, bwd


def act_size(act, a):
    """The size of the terms act(a) rounds in float32. gelu's 1 + erf loses digits where erf
    is near -1, so its terms are |a| / 2 and |a erf| / 2."""
    if act == "silu":
        return F.silu(a).abs()
    if act == "gelu":
        return 0.5 * a.abs() * (1 + torch.erf(a / 2**0.5).abs())
    t = torch.tanh(0.7978845608028654 * (a + 0.044715 * a**3))
    return 0.5 * a.abs() * (1 + t.abs() + (1 - t * t) * 0.7978845608028654 * (a.abs() + 0.044715 * a.abs() ** 3))


def act_grad_size(act, a):
    """The size of the terms act'(a) rounds in float32 (sol_kernels.fused_ops), each with the
    error its own inputs carry:
    - silu: s (1 + a (1 - s)), with s's error passing into 1 - s and a (1 - s).
    - gelu: cdf + a pdf, cdf as in act_size and pdf = exp(-a^2 / 2), whose rounded exponent
      gives it a relative error of a^2 / 2.
    - gelu_tanh: (1 + t) / 2 + (a / 2) (1 - t^2) k(a), where 1 - t^2 loses digits as t nears 1.
    """
    if act == "silu":
        s = torch.sigmoid(a)
        return s * (1 + a.abs() * (1 - s) + a.abs() * s)
    if act == "gelu":
        pdf = torch.exp(-0.5 * a * a) * 0.3989422804014327
        return 0.5 * (1 + torch.erf(a / 2**0.5).abs()) + a.abs() * pdf * (1 + 0.5 * a * a)
    t = torch.tanh(0.7978845608028654 * (a + 0.044715 * a**3))
    inner_grad = 0.7978845608028654 * (1 + 3 * 0.044715 * a * a)
    return 0.5 * (1 + t.abs()) + 0.5 * a.abs() * (1 - t * t + 2 * t.abs()) * inner_grad


# ---- cross-entropy over the last dim of logits (N, V), with an int64 target (N,) ----
# Options: reduction ("mean" or "sum"), ignore_index, label_smoothing. One row in eight is
# ignored; values "ignored" ignores every row, which makes the mean NaN, as in torch.

CE_OPTIONS = (("reduction", "mean"), ("ignore_index", -100), ("label_smoothing", 0.0))


def ce_case(n, v, dtype, values="normal", layout="contiguous", seed=0, **options):
    return FusedCase((n, v), dtype, values, layout, tuple((dict(CE_OPTIONS) | options).items()), seed)


def ce_logits_and_target(case, gen):
    n, v = case.shape
    values = "normal" if case.values == "ignored" else case.values
    x = tensor((n, v), case.dtype, gen, values, offset=int(case.layout == "offset"))
    target = torch.randint(0, v, (n,), generator=gen, device=gen.device)
    ignored = torch.ones(n, dtype=torch.bool, device=gen.device) if case.values == "ignored" else \
        torch.rand(n, generator=gen, device=gen.device) < 1 / 8
    target[ignored] = case_options(case)["ignore_index"]
    return x, target


def ce_loss(x, target, reduction, ignore_index, label_smoothing):
    return F.cross_entropy(x, target, reduction=reduction, ignore_index=ignore_index, label_smoothing=label_smoothing)


def ce_fwd_torch(x, target, *, out, ignore_index, **options):
    """torch's loss, its log-sum-exp of each row in float32 and its count of rows not ignored."""
    loss, lse, total_weight = out
    loss.copy_(ce_loss(x, target, ignore_index=ignore_index, **options))
    lse.copy_(torch.logsumexp(x.float(), -1))
    total_weight.copy_((target != ignore_index).sum())


def ce_fwd_ref64(x, target, *, ignore_index, **options):
    x = x.double()
    return ce_loss(x, target, ignore_index=ignore_index, **options), torch.logsumexp(x, -1), (target != ignore_index).sum()


def ce_fwd_sum_size(x, target, reduction, ignore_index, label_smoothing):
    """lse = m + log(sum exp(x - m)): each exp(x - m) carries the error of x - m, so the sum
    carries mean_p |x - m|, besides lse's own rounding. A row's loss
    lse - (1 - eps) x_t - eps mean(x) adds the sizes of its terms, and the loss over the rows
    those of the rows' losses."""
    x = x.double()
    lse = torch.logsumexp(x, -1)
    m = x.amax(-1, keepdim=True)
    p = torch.exp(x - lse[:, None])
    lse_size = 1 + (p * (x - m).abs()).nan_to_num(0, 0, 0).sum(-1)
    valid = target != ignore_index
    x_t = x.gather(1, target.clamp(0, x.shape[1] - 1)[:, None])[:, 0]
    row_size = lse.abs() + lse_size + (1 - label_smoothing) * x_t.abs() + label_smoothing * x.abs().mean(-1)
    row_loss = lse - (1 - label_smoothing) * x_t - label_smoothing * x.mean(-1)
    total = torch.where(valid, row_size + row_loss.abs(), 0.0).nan_to_num(0, 0, 0).sum()
    if reduction == "mean":
        total = total / valid.sum().clamp_min(1)
    return total, lse_size.nan_to_num(0, 0, 0), torch.zeros(())


def ce_bwd_inputs(case, gen):
    x, target = ce_logits_and_target(case, gen)
    ignore_index = case_options(case)["ignore_index"]
    lse = torch.logsumexp(x.float(), -1)
    total_weight = (target != ignore_index).sum().float()
    g = torch.randn((), generator=gen, device=gen.device).to(case.dtype)
    return x, target, lse, total_weight, g


def ce_bwd_torch_fn(x, target, lse, total_weight, g, *, out, **options):  # autograd, on the logits
    x = x.detach().requires_grad_()
    ce_loss(x, target, **options).backward(g)
    out.copy_(x.grad)


def ce_bwd_torch_inputs(x, target, lse, total_weight, g, **options):
    """What torch's forward saves: the log-softmax, and nll_loss's total_weight in x's dtype."""
    return torch.log_softmax(x, -1), target, g, total_weight.to(x.dtype)


def ce_bwd_torch_call(logp, target, g, total_weight, *, reduction, ignore_index, label_smoothing):
    """The kernels autograd runs for cross_entropy's backward, from the saved log-softmax."""
    red = 1 if reduction == "mean" else 2
    d = aten.nll_loss_backward(g * (1 - label_smoothing), logp, target, None, red, ignore_index, total_weight)
    if label_smoothing:
        scale = -g * label_smoothing / logp.shape[1]
        if reduction == "mean":
            scale = scale / total_weight
        d = d + torch.where(target == ignore_index, 0.0, scale)[:, None].to(d.dtype)
    return aten._log_softmax_backward_data(d, logp, 1, logp.dtype)


def ce_bwd_ref64(x, target, lse, total_weight, g, **options):
    x = x.double().requires_grad_()
    ce_loss(x, target, **options).backward(g.double())
    return x.grad


def ce_bwd_sum_size(x, target, lse, total_weight, g, *, reduction, ignore_index, label_smoothing):
    """dx = g' (p - (1 - eps) [j == t] - eps / V) with p = exp(x - lse): x - lse is rounded at
    |x| + |lse|, which p carries relatively, and the subtraction at the size of its terms."""
    x = x.double()
    lse64 = torch.logsumexp(x, -1, keepdim=True)
    p = torch.exp(x - lse64)
    scale = g.double().abs() / (total_weight.double() if reduction == "mean" else 1.0)
    hit = torch.zeros_like(x).scatter_(1, target.clamp(0, x.shape[1] - 1)[:, None], 1 - label_smoothing)
    size = scale * (p * (1 + x.abs() + lse64.abs()) + hit + label_smoothing / x.shape[1])
    return torch.where((target == ignore_index)[:, None], 0.0, size).nan_to_num(0, 0, 0)


def ce_dev_cases():
    cases = []
    for d in DTYPES:
        cases += [ce_case(63, v, d) for v in (3, 100, 1021, 4099, 32000, 65536)]
        cases += [ce_case(17, v, d) for v in (128256, 262144)]
        for v in (1021, 32000):
            cases += [ce_case(63, v, d, reduction="sum"), ce_case(63, v, d, label_smoothing=0.1),
                      ce_case(63, v, d, reduction="sum", label_smoothing=0.1), ce_case(63, v, d, ignore_index=0),
                      ce_case(63, v, d, layout="offset")]
            cases += [ce_case(63, v, d, values=k) for k in ("wide", "special", "ignored")]
        cases += [ce_case(1, 262144, d), ce_case(2, 2**20 + 3, d)]  # few rows: the row reduction splits
        # short rows of special values: most rows hold an inf or a NaN, ignored rows among them
        cases += [ce_case(256, 7, d, values="special", **o) for o in ({}, {"ignore_index": 0}, {"label_smoothing": 0.1},
                                                                       {"reduction": "sum", "label_smoothing": 0.1})]
    return cases


def ce_heldout_cases(count=100):
    rng = heldout_rng("cross_entropy")
    cases = []
    for _ in range(count):
        v = max(2, round(2 ** rng.uniform(1, 18)))
        n = rng.randint(1, max(1, min(256, 2**22 // v)))
        cases.append(ce_case(n, v, rng.choice(DTYPES), rng.choice(("normal", "normal", "wide", "special", "ignored")),
                             rng.choice(("contiguous", "contiguous", "offset")), rng.getrandbits(63),
                             reduction=rng.choice(("mean", "sum")), ignore_index=rng.choice((-100, -100, 0)),
                             label_smoothing=rng.choice((0.0, 0.0, 0.1))))
    return cases


CE_PERF_CASES = [ce_case(2**27 // v, v, torch.bfloat16) for v in (32000, 50257, 128256, 151936, 262144)] + \
    [ce_case(2**27 // 128256, 128256, torch.bfloat16, label_smoothing=0.1)]

CE_FWD = Op("cross_entropy_fwd", cross_entropy_fwd_builder, ce_logits_and_target, ce_fwd_torch, ce_loss, ce_fwd_ref64,
            nbytes=lambda x, target, **o: nbytes(x, target) + 4 * x.shape[0] + 8,
            make_out=lambda x, target, **o: (torch.empty((), dtype=x.dtype, device=x.device),
                                             torch.empty(x.shape[0], device=x.device), torch.empty((), device=x.device)),
            rule=("sum_scaled", "sum_scaled", "exact"), dev_cases=ce_dev_cases, heldout_cases=ce_heldout_cases,
            perf_cases=CE_PERF_CASES, sum_size=ce_fwd_sum_size, options=case_options)
CE_BWD = Op("cross_entropy_bwd", cross_entropy_bwd_builder, ce_bwd_inputs, ce_bwd_torch_fn, ce_bwd_torch_call,
            ce_bwd_ref64, nbytes=lambda x, target, lse, *_, **o: 2 * x.nbytes + nbytes(target, lse),
            make_out=lambda x, *_, **o: torch.empty_like(x, memory_format=torch.contiguous_format), rule="sum_scaled",
            dev_cases=ce_dev_cases, heldout_cases=ce_heldout_cases, perf_cases=CE_PERF_CASES, sum_size=ce_bwd_sum_size,
            options=case_options, torch_inputs=ce_bwd_torch_inputs)


# ---- RoPE on q (B, T, Hq, D) and k (B, T, Hk, D) ----
# A case's shape is (B, T, Hq, Hk, D). Options: interleaved, offset. Layouts: "contiguous", "qkv"
# (q and k are views of one (B, T, Hq + 2 Hk, D) projection), "offset" (one element into each
# allocation). The tables are float32 cos and sin of position p times 10000^(-2i/D).

def rope_inputs(case, gen):
    b, t, hq, hk, d = case.shape
    values = case.values
    if case.layout == "qkv":
        qkv = tensor((b, t, hq + 2 * hk, d), case.dtype, gen, values)
        q, k = qkv[:, :, :hq], qkv[:, :, hq:hq + hk]
    else:
        offset = int(case.layout == "offset")
        q, k = (tensor((b, t, h, d), case.dtype, gen, values, offset) for h in (hq, hk))
    positions = t + case_options(case)["offset"] + 3
    angles = torch.arange(positions, dtype=torch.float64, device=gen.device)[:, None] * \
        10000.0 ** (-torch.arange(0, d, 2, dtype=torch.float64, device=gen.device) / d)
    return q, k, torch.cos(angles).float(), torch.sin(angles).float()


def rope_torch(q, k, cos, sin, *, offset, interleaved, backward=False):
    """The rotation as models write it in torch (Llama's rotate_half, GPT-J's rotate_every_two),
    with the tables cast to q's dtype. The backward rotates by the opposite angle."""
    t = q.shape[1]
    c, s = cos[offset:offset + t], sin[offset:offset + t]
    if backward:
        s = -s
    c, s = (z.repeat_interleave(2, -1) if interleaved else torch.cat([z, z], -1) for z in (c, s))
    c, s = (z[:, None, :].to(q.dtype) for z in (c, s))

    def rotate(x):
        if interleaved:
            return torch.stack([-x[..., 1::2], x[..., ::2]], -1).flatten(-2)
        x1, x2 = x.chunk(2, -1)
        return torch.cat([-x2, x1], -1)

    return q * c + rotate(q) * s, k * c + rotate(k) * s


def rope_sum_size(q, k, cos, sin, *, offset, interleaved, backward=False):
    """Each output is x1 cos - x2 sin (or x2 cos + x1 sin): the size of the two products."""
    t = q.shape[1]
    c, s = (z[offset:offset + t].double().abs() for z in (cos, sin))
    c, s = (z.repeat_interleave(2, -1) if interleaved else torch.cat([z, z], -1) for z in (c, s))
    c, s = c[:, None, :], s[:, None, :]

    def partner(x):
        if interleaved:
            return torch.stack([x[..., 1::2], x[..., ::2]], -1).flatten(-2)
        x1, x2 = x.chunk(2, -1)
        return torch.cat([x2, x1], -1)

    return tuple(x.double().abs() * c + partner(x.double().abs()) * s for x in (q, k))


def rope_dev_cases():
    cases = []
    for d in DTYPES:
        for shape in ((1, 1, 1, 1, 2), (2, 17, 4, 2, 64), (2, 33, 8, 8, 128), (1, 7, 3, 1, 96), (1, 5, 2, 2, 6)):
            for interleaved in (False, True):
                for layout in ("contiguous", "qkv", "offset"):
                    cases.append(FusedCase(shape, d, layout=layout, options=(("offset", 5), ("interleaved", interleaved))))
            cases.append(FusedCase(shape, d, values="wide", options=(("offset", 0), ("interleaved", False))))
            for interleaved in (False, True):  # inf, -inf and NaN in q and k
                cases.append(FusedCase(shape, d, values="edge", options=(("offset", 0), ("interleaved", interleaved))))
    return cases


def rope_heldout_cases(count=100):
    rng = heldout_rng("rope")
    cases = []
    for _ in range(count):
        hk = rng.choice((1, 2, 4, 8))
        shape = (rng.randint(1, 4), rng.randint(1, 300), hk * rng.choice((1, 2, 4)), hk,
                 rng.choice((2, 6, 16, 32, 64, 80, 96, 128, 256)))
        options = (("offset", rng.choice((0, 0, rng.randint(1, 1000)))), ("interleaved", rng.random() < 0.5))
        cases.append(FusedCase(shape, rng.choice(DTYPES), rng.choice(("normal", "normal", "wide", "edge")),
                               rng.choice(("contiguous", "qkv", "offset")), options, rng.getrandbits(63)))
    return cases


# 4 x 4096 tokens: q is 2^26 elements, far above L2, and the float64 check of the timed graph
# still fits in a 16 GB card (8 x 4096 did not)
ROPE_PERF_CASES = [FusedCase((4, 4096, 32, 8, 128), torch.bfloat16, layout=layout, options=(("offset", 0), ("interleaved", i)))
                   for layout, i in (("contiguous", False), ("contiguous", True), ("qkv", False))] + \
    [FusedCase((4, 4096, 32, 32, 64), torch.bfloat16, options=(("offset", 0), ("interleaved", False)))]


def rope_op(backward):
    def build(q, k, cos, sin, **o):
        return rope_builder(q, k, cos, sin, backward=backward, **o)

    def torch_fn(*xs, out, **o):
        copy_into(out, rope_torch(*xs, backward=backward, **o))

    def ref64(q, k, cos, sin, **o):
        return rope_torch(q.double(), k.double(), cos.double(), sin.double(), backward=backward, **o)

    def make_out(q, k, *_, **o):
        return tuple(torch.empty(x.shape, dtype=x.dtype, device=x.device) for x in (q, k))

    def rope_nbytes(q, k, cos, sin, **o):  # the tables' rows for the T positions
        return 2 * (q.numel() + k.numel()) * q.element_size() + 2 * q.shape[1] * cos.shape[1] * 4

    return Op("rope_bwd" if backward else "rope_fwd", build, rope_inputs, torch_fn,
              lambda *xs, **o: rope_torch(*xs, backward=backward, **o), ref64, nbytes=rope_nbytes, make_out=make_out,
              rule="sum_scaled", dev_cases=rope_dev_cases, heldout_cases=rope_heldout_cases, perf_cases=ROPE_PERF_CASES,
              sum_size=lambda *xs, **o: rope_sum_size(*xs, backward=backward, **o), options=case_options)


# ---- residual add, then rms_norm or layer_norm over the last dim ----
# Over the norms' cases. The forward returns (x + residual, the norm of it, its statistics);
# the backward takes the gradients of both outputs (dy for the norm's, ds for the sum's), the
# sum and the statistics, and returns the gradient of x (also the residual's) and the
# weight's, then for layer the bias's.

def norm_torch(kind, s, w, b=None):
    if kind == "rms":
        return aten._fused_rms_norm(s, s.shape[-1:], w, NORM_EPS)
    return aten.native_layer_norm(s, s.shape[-1:], w, b, NORM_EPS)


def norm_ref64(kind, s, w, b=None):
    s, w = s.double(), w.double()
    if kind == "rms":
        r = (s.square().mean(-1, keepdim=True) + NORM_EPS).rsqrt()
        return s * r * w, r
    m = s.mean(-1, keepdim=True)
    r = ((s - m).square().mean(-1, keepdim=True) + NORM_EPS).rsqrt()
    return (s - m) * r * w + b.double(), m, r


def add_norm_inputs(kind, case, gen):
    x = make_tensor(case, gen)
    residual = make_tensor(replace(case, values="normal"), gen)
    params = [make_tensor(replace(case, rows=1, offset=0, values="normal"), gen)[0] for _ in range(1 if kind == "rms" else 2)]
    return x, residual, *params


def add_norm_fwd(kind):
    def torch_call(x, residual, *params):
        s = x + residual
        return s, *norm_torch(kind, s, *params)

    def ref64(x, residual, *params):
        # torch and the kernel normalise the sum rounded to the inputs' dtype, which they also
        # write out; normalising the exact sum would count that rounding as torch's error
        s = (x + residual).double()
        return s, *norm_ref64(kind, s, *params)

    def sum_size(x, residual, *params):
        sizes = (rms_norm_sum_size if kind == "rms" else layer_norm_sum_size)(x + residual, *params)
        return torch.zeros(()), *(t.nan_to_num(0.0, 0.0, 0.0) for t in sizes)

    n_stats = 1 if kind == "rms" else 2
    return Op(f"add_{kind}_norm_fwd", lambda x, residual, *p: add_norm_fwd_builder(kind, x, residual, *p, eps=NORM_EPS),
              lambda case, gen: add_norm_inputs(kind, case, gen), lambda *xs, out: copy_into(out, torch_call(*xs)),
              # x and the residual read, the sum and the output written, then the params and stats
              torch_call, ref64, nbytes=lambda x, residual, *params: 4 * x.nbytes + nbytes(*params) + 4 * x.shape[0] * n_stats,
              make_out=lambda *xs: outputs_like(torch_call(*xs), xs[0].device), rule=("exact",) + ("sum_scaled",) * (1 + n_stats),
              dev_cases=dev_cases, heldout_cases=heldout_cases, perf_cases=NORM_PERF_CASES, sum_size=sum_size)


def add_norm_bwd(kind):
    def make_inputs(case, gen):
        x, residual, *params = add_norm_inputs(kind, case, gen)
        s = x + residual
        dy, ds = (make_tensor(replace(case, values="normal", offset=0), gen) for _ in range(2))
        return dy, ds, s, params[0], *norm_torch(kind, s, *params)[1:]

    def torch_call(dy, ds, s, w, *stats):
        if kind == "rms":
            dx, dw = aten._fused_rms_norm_backward(dy, s, s.shape[-1:], stats[0], w, [True, True])
            return dx + ds, dw
        # torch reads only the bias's shape and dtype, for db, which w shares
        dx, dw, db = aten.native_layer_norm_backward(dy, s, s.shape[-1:], *stats, w, w, [True, True, True])
        return dx + ds, dw, db

    def ref64(dy, ds, s, w, *stats):
        s, w = s.double().requires_grad_(), w.double().requires_grad_()
        b = torch.zeros_like(w, requires_grad=True)
        y = F.rms_norm(s, s.shape[-1:], w, NORM_EPS) if kind == "rms" else F.layer_norm(s, s.shape[-1:], w, b, NORM_EPS)
        y.backward(dy.double())
        return (s.grad + ds.double(), w.grad) + ((b.grad,) if kind == "layer" else ())

    def sum_size(dy, ds, s, w, *stats):
        """With r the rstd, h = (s - mu) r the normalised input (mu = 0 for rms), and the row
        means c0 = mean(w dy) and c1 = mean(w dy s) that the kernel takes:
        dx = r (w dy - c0 - (s - mu) r^2 (c1 - mu c0)) + ds rounds each of those terms, and
        c1 - mu c0 cancels to mean(w dy h) / r. dw sums dy (s - mu) r and db sums dy."""
        dy, ds, s, w = (t.double() for t in (dy, ds, s, w))
        mu = torch.zeros_like(s[..., :1]) if kind == "rms" else s.mean(-1, keepdim=True)
        r = ((s - mu).square().mean(-1, keepdim=True) + NORM_EPS).rsqrt()
        wdy = w * dy
        c0 = wdy.abs().mean(-1, keepdim=True) * (kind == "layer")
        c1 = (wdy * s).abs().mean(-1, keepdim=True) + mu.abs() * c0
        dx = r * (wdy.abs() + c0 + (s - mu).abs() * r * r * c1) + ds.abs()
        rows = tuple(range(s.dim() - 1))
        dw = (dy.abs() * (s.abs() + mu.abs()) * r).sum(rows)
        sizes = (dx, dw) + ((dy.abs().sum(rows),) if kind == "layer" else ())
        return tuple(t.nan_to_num(0.0, 0.0, 0.0) for t in sizes)

    return Op(f"add_{kind}_norm_bwd", lambda *xs: add_norm_bwd_builder(kind, *xs), make_inputs,
              lambda *xs, out: copy_into(out, torch_call(*xs)), torch_call, ref64,
              # dy, ds, s, w and the statistics read, dx, dw (and db) written
              nbytes=lambda dy, ds, s, w, *stats: 4 * s.nbytes + nbytes(*stats) + w.nbytes * (2 if kind == "rms" else 3),
              make_out=lambda dy, ds, s, w, *stats: (torch.empty_like(s),) + tuple(torch.empty_like(w) for _ in stats),
              rule="sum_scaled", dev_cases=dev_cases, heldout_cases=heldout_cases, perf_cases=NORM_PERF_CASES,
              sum_size=sum_size)


# ---- one AdamW step over a list of 1-D tensors ----
# A case's shape is the tensors' lengths. The inputs are (params..., grads..., exp_avgs...,
# exp_avg_sqs...), the moments float32, and the outputs (params..., exp_avgs...,
# exp_avg_sqs...) after the step. The options are AdamW's and the step number, counted from 1.

def adamw_case(lengths, dtype, values="normal", seed=0, **options):
    o = {"lr": 1e-3, "beta1": 0.9, "beta2": 0.999, "eps": 1e-8, "weight_decay": 0.01, "step": 10} | options
    return FusedCase(tuple(lengths), dtype, values, options=tuple(o.items()), seed=seed)


def lists(xs):
    n = len(xs) // 4
    return [list(xs[i * n:(i + 1) * n]) for i in range(4)]


def adamw_inputs(case, gen):
    scale = 100.0 if case.values == "wide" else 1.0
    params = [torch.randn(n, generator=gen, device=gen.device).to(case.dtype) for n in case.shape]
    grads = [(torch.randn(n, generator=gen, device=gen.device) * 0.1 * scale).to(case.dtype) for n in case.shape]
    if case.values == "edge":  # an overflowed backward leaves inf, -inf and NaN in the gradients
        for g in grads:
            u = torch.rand(g.shape, generator=gen, device=gen.device)
            g[u < 0.01], g[(u >= 0.01) & (u < 0.02)], g[(u >= 0.02) & (u < 0.03)] = float("inf"), float("-inf"), float("nan")
    exp_avgs = [torch.randn(n, generator=gen, device=gen.device) * 0.01 * scale for n in case.shape]
    exp_avg_sqs = [torch.rand(n, generator=gen, device=gen.device) * 1e-3 * scale**2 for n in case.shape]
    return *params, *grads, *exp_avgs, *exp_avg_sqs


def adamw_build(*xs, **o):
    kernel = adamw_builder(*lists(xs))

    def fn(*xs, out):
        n = len(out) // 3
        return kernel(*lists(xs), out=(out[:n], out[n:2 * n], out[2 * n:]), **o)

    return fn


def adamw_torch_fn(*xs, out, lr, beta1, beta2, eps, weight_decay, step):
    """torch's fused AdamW, on float32 copies where the parameters are 16-bit: torch keeps
    the moments in the parameters' dtype and has no step with float32 moments for them."""
    params, grads, exp_avgs, exp_avg_sqs = ([t.float().clone() for t in ts] for ts in lists(xs))
    steps = [torch.tensor(float(step), device=xs[0].device) for _ in params]
    torch._fused_adamw_(params, grads, exp_avgs, exp_avg_sqs, [], steps, lr=lr, beta1=beta1, beta2=beta2,
                        weight_decay=weight_decay, eps=eps, amsgrad=False, maximize=False)
    copy_into(out, params + exp_avgs + exp_avg_sqs)


def adamw_torch_inputs(*xs, step, **o):
    """What torch.optim.AdamW(fused=True) holds for these parameters: moments in their dtype,
    and a float32 step tensor each on the parameters' device."""
    params, grads, exp_avgs, exp_avg_sqs = lists(xs)
    dtype = params[0].dtype
    steps = [torch.tensor(float(step - 1), device=params[0].device) for _ in params]
    return *params, *grads, *(t.to(dtype) for t in exp_avgs), *(t.to(dtype) for t in exp_avg_sqs), *steps


def adamw_torch_call(*xs, lr, beta1, beta2, eps, weight_decay, step):
    """torch.optim.AdamW(fused=True)'s step, in place: one kernel over all the tensors, as ours
    is. torch has no fused step with float32 moments for 16-bit parameters, so for those it
    moves 14 bytes per element to our 22."""
    n = len(xs) // 5
    groups = [list(xs[i * n:(i + 1) * n]) for i in range(5)]
    adamw_step(*groups[:4], [], groups[4], fused=True, amsgrad=False, beta1=beta1, beta2=beta2, lr=lr,
               weight_decay=weight_decay, eps=eps, maximize=False)


def adamw_ref64(*xs, lr, beta1, beta2, eps, weight_decay, step):
    """torch.optim.AdamW itself, in float64, from the same state."""
    params, grads, exp_avgs, exp_avg_sqs = ([t.double().clone() for t in ts] for ts in lists(xs))
    opt = torch.optim.AdamW(params, lr=lr, betas=(beta1, beta2), eps=eps, weight_decay=weight_decay, foreach=False)
    for p, g, m, v in zip(params, grads, exp_avgs, exp_avg_sqs):
        p.grad = g
        opt.state[p] = {"step": torch.tensor(float(step - 1), dtype=torch.float64), "exp_avg": m, "exp_avg_sq": v}
    opt.step()
    return tuple(params) + tuple(opt.state[p]["exp_avg"] for p in params) + tuple(opt.state[p]["exp_avg_sq"] for p in params)


def adamw_sum_size(*xs, lr, beta1, beta2, eps, weight_decay, step):
    """m' = beta1 m + (1 - beta1) g and v' = beta2 v + (1 - beta2) g^2 add terms of their own
    size; p' = p - lr wd p - step_size m' / denom subtracts the update from p."""
    params, grads, exp_avgs, exp_avg_sqs = ([t.double() for t in ts] for ts in lists(xs))
    step_size, bias2_sqrt = lr / (1 - beta1**step), (1 - beta2**step) ** 0.5
    m_size = [beta1 * m.abs() + (1 - beta1) * g.abs() for m, g in zip(exp_avgs, grads)]
    v_new = [beta2 * v + (1 - beta2) * g * g for v, g in zip(exp_avg_sqs, grads)]
    p_size = [p.abs() + step_size * ms / (v.sqrt() / bias2_sqrt + eps) for p, ms, v in zip(params, m_size, v_new)]
    return tuple(p_size) + tuple(m_size) + tuple(v_new)


def adamw_dev_cases():
    cases = []
    for d in DTYPES:
        cases += [adamw_case((1, 37, 1000, 4099, 65536), d), adamw_case((1000, 37), d, step=1),
                  adamw_case((1000, 37), d, weight_decay=0.0, lr=1e-2), adamw_case((4099,), d, values="wide"),
                  adamw_case((4099, 37), d, values="edge"),
                  adamw_case(tuple(range(1, 40, 2)), d)]  # 20 tensors: more than one launch
    return cases


def adamw_heldout_cases(count=50):
    rng = heldout_rng("adamw")
    cases = []
    for _ in range(count):
        lengths = [max(1, round(2 ** rng.uniform(0, 18))) for _ in range(rng.randint(1, 40))]
        cases.append(adamw_case(lengths, rng.choice(DTYPES), rng.choice(("normal", "normal", "wide", "edge")), rng.getrandbits(63),
                                lr=rng.choice((1e-4, 1e-3, 1e-2)), weight_decay=rng.choice((0.0, 0.01, 0.1)),
                                step=rng.choice((1, 2, 10, 1000))))
    return cases


ADAMW = Op("adamw", adamw_build, adamw_inputs, adamw_torch_fn, adamw_torch_call, adamw_ref64,
           nbytes=lambda *xs, **o: nbytes(*xs) + nbytes(*lists(xs)[0], *lists(xs)[2], *lists(xs)[3]),
           make_out=lambda *xs, **o: tuple(torch.empty_like(t) for ts in (lists(xs)[0], lists(xs)[2], lists(xs)[3]) for t in ts),
           rule="sum_scaled", dev_cases=adamw_dev_cases, heldout_cases=adamw_heldout_cases,
           perf_cases=[adamw_case((2**22,) * 8, torch.bfloat16), adamw_case((2**22,) * 8, torch.float32),
                       adamw_case((2**17,) * 256, torch.bfloat16)],
           sum_size=adamw_sum_size, options=case_options, torch_inputs=adamw_torch_inputs,
           note="the bfloat16 rows are not like for like. torch's fused step has no float32 moments for "
                "16-bit parameters, so it moves 14 bytes per element to our 22, and the speedup there is "
                "that byte ratio; compare SoL. torch.compile is n/a: Dynamo does not trace the fused step, "
                "which is already one kernel.",
           compiled=False)


FUSED_OPS = {op.name: op for op in (
    *glu_ops("swiglu", "silu"), *glu_ops("geglu", "gelu"), *glu_ops("geglu_tanh", "gelu_tanh"),
    CE_FWD, CE_BWD, rope_op(False), rope_op(True),
    add_norm_fwd("rms"), add_norm_bwd("rms"), add_norm_fwd("layer"), add_norm_bwd("layer"), ADAMW)}
