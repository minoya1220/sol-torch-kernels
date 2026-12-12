"""The fused ops' error bounds (rule 5 of docs/precision.md): each kernel's algorithm, run in
float32 on the CPU (rms_norm's backward on the GPU, where torch has its only kernel), passes,
and a known cheat fails by at least 2x. Then a GPU check that the AdamW kernel holds over
several steps."""

import pytest
import torch

from sol_eval.cases import Case
from sol_eval.check import as_tuple, check, compare_all, references
from sol_eval.fused import FUSED_OPS as OPS
from sol_eval.fused import FusedCase, adamw_case, ce_case, lists
from sol_kernels.fused_ops import cross_entropy_fwd_builder, halves
from test_check import over_bound


def worst(op, y, refs):
    """The largest error over all outputs, as a multiple of its bound."""
    rules = op.rule if isinstance(op.rule, tuple) else (op.rule,) * len(refs[0])
    return max(over_bound(a, t, r, rule, size) for a, t, r, rule, size in zip(as_tuple(y), *refs[:2], rules, refs[2])
               if rule != "exact")


def setup(name, case, device="cpu"):
    op = OPS[name]
    inputs, options = op.make_inputs(case, torch.Generator(device).manual_seed(0)), op.options(case)
    return op, inputs, options, references(op, inputs, options)


def blocked_sum(x, dtype, chains=256):
    """Sums over the last dim as a kernel takes them: chains partial sums kept in dtype, then
    added left to right."""
    x = torch.nn.functional.pad(x.float(), (0, -x.shape[-1] % chains)).unflatten(-1, (-1, chains))
    s = torch.zeros(x.shape[:-2] + (chains,), dtype=dtype, device=x.device)
    for k in range(x.shape[-2]):
        s = (s.float() + x[..., k, :]).to(dtype)
    total = torch.zeros(x.shape[:-2], dtype=dtype, device=x.device)
    for k in range(chains):
        total = (total.float() + s[..., k].float()).to(dtype)
    return total.float()


# ---- geglu forward, 16-bit: gelu without 1 + erf against with it (float32 takes torch's form) ----

def gelu_f32(act, a, cancels):
    """gelu(a) in float32, as the kernel takes it, or through 1 + erf(z) (1 + tanh(z)), which
    cancels for negative a."""
    if act == "gelu":
        if cancels:
            return 0.5 * a * (1 + torch.erf(a * 0.7071067811865476))
        return 0.5 * a * torch.erfc(a * -0.7071067811865476)
    u = 0.7978845608028654 * (a + 0.044715 * a * a * a)
    return 0.5 * a * (1 + torch.tanh(u)) if cancels else a / (1 + torch.exp(-2 * u))


@pytest.mark.parametrize("name,act", [("geglu", "gelu"), ("geglu_tanh", "gelu_tanh")])
def test_glu_forward_bound(name, act):
    # float16 over a wide range: a small gelu(a) times a large b lands in the normal range
    op, (x,), _, refs = setup(f"{name}_fwd", Case(63, 4099, torch.float16, values="wide"))
    a, b = (t.float() for t in halves(x))

    def kernel(cancels):
        return (gelu_f32(act, a, cancels) * b).half()

    assert compare_all(op, kernel(False), refs) is None
    assert worst(op, kernel(True), refs) >= 2


# ---- swiglu and geglu backward: act'(a) in float32 against act'(a) in bfloat16 ----

def glu_grad(act, a):
    """The kernel's derivative, in a's dtype at every step."""
    if act == "silu":
        s = 1 / (1 + torch.exp(-a))
        return s * (1 + a * (1 - s))
    if act == "gelu":
        return 0.5 * torch.erfc(a * -0.7071067811865476) + a * (torch.exp(a * a * -0.5) * 0.3989422804014327)
    u = 0.7978845608028654 * (a + 0.044715 * a * a * a)
    s, s_minus = 1 / (1 + torch.exp(-2 * u)), 1 / (1 + torch.exp(2 * u))
    return s + 2 * a * s * s_minus * 0.7978845608028654 * (1 + 3 * 0.044715 * a * a)


@pytest.mark.parametrize("name,act", [("swiglu", "silu"), ("geglu", "gelu"), ("geglu_tanh", "gelu_tanh")])
def test_glu_backward_bound(name, act):
    op, (dy, x), _, refs = setup(f"{name}_bwd", Case(63, 4099, torch.float32, values="wide"))
    a, b = halves(x)
    act_a = {"silu": torch.nn.functional.silu, "gelu": torch.nn.functional.gelu}.get(
        act, lambda z: torch.nn.functional.gelu(z, approximate="tanh"))

    def kernel(grad_dtype):
        da = dy * b * glu_grad(act, a.to(grad_dtype)).float()
        return torch.cat([da, dy * act_a(a)], -1)

    assert compare_all(op, kernel(torch.float32), refs) is None
    assert worst(op, kernel(torch.bfloat16), refs) >= 2


# ---- cross-entropy: the row sums in float32 against bfloat16 ----

def approx_exp(y):
    """The kernel's approximate exp: exp2 of y * log2(e) rounded to float32, off by up to 2^-22
    relative (PTX's bound for ex2.approx), with results below float32's normal range flushed."""
    e = torch.exp2((y * 1.4426950408889634).float())
    sign = torch.randint(0, 2, y.shape, generator=torch.Generator().manual_seed(0)) * 2 - 1
    e = e * (1 + sign * 2.0**-22)
    return torch.where(e < 2.0**-126, 0.0, e)


def ce_forward(x, target, dtype, reduction, ignore_index, label_smoothing):
    x = x.float()
    m = x.amax(-1, keepdim=True)
    lse = m[:, 0] + torch.log(blocked_sum(approx_exp(x - m), dtype))
    x_t = x.gather(1, target.clamp(0, x.shape[1] - 1)[:, None])[:, 0]
    loss = lse - (1 - label_smoothing) * x_t - label_smoothing * blocked_sum(x, dtype) / x.shape[1]
    valid = target != ignore_index
    total = blocked_sum(torch.where(valid, loss, 0.0)[None], dtype)[0]
    count = valid.sum().float()
    return (total / count if reduction == "mean" else total), lse, count


@pytest.mark.parametrize("dtype", [torch.bfloat16, torch.float32])
def test_cross_entropy_forward_bound(dtype):
    case = ce_case(63, 32000, dtype, label_smoothing=0.1)
    op, (x, target), options, refs = setup("cross_entropy_fwd", case)

    def kernel(sum_dtype):
        loss, lse, count = ce_forward(x, target, sum_dtype, **options)
        return loss.to(dtype), lse, count

    assert compare_all(op, kernel(torch.float32), refs) is None
    assert worst(op, kernel(torch.bfloat16), refs) >= 2


def test_cross_entropy_backward_bound():
    # float32 logits, where torch's own error is small: a log-sum-exp kept in bfloat16 fails
    op, (x, target, lse, total_weight, g), options, refs = setup("cross_entropy_bwd", ce_case(63, 4099, torch.float32,
                                                                                               label_smoothing=0.1))
    hit = torch.zeros_like(x).scatter_(1, target.clamp(0, x.shape[1] - 1)[:, None], 0.9)

    def kernel(lse):
        d = (g / total_weight) * (torch.exp(x - lse[:, None]) - hit - 0.1 / x.shape[1])
        return torch.where((target == -100)[:, None], 0.0, d)

    assert compare_all(op, kernel(lse), refs) is None
    assert worst(op, kernel(lse.bfloat16().float()), refs) >= 2


def test_cross_entropy_rejects_out_of_range_target():
    # torch raises on such a target; the kernel would give a loss of lse
    x, target = torch.randn(4, 10), torch.tensor([0, 9, -100, 10])
    with pytest.raises(ValueError, match="outside"):
        cross_entropy_fwd_builder(x, target, reduction="mean", ignore_index=-100, label_smoothing=0.0)


# ---- RoPE: float32 tables against tables in bfloat16 ----

@pytest.mark.parametrize("interleaved", [False, True])
def test_rope_bound(interleaved):
    case = FusedCase((2, 33, 8, 2, 128), torch.float32, options=(("offset", 5), ("interleaved", interleaved)))
    op, (q, k, cos, sin), options, refs = setup("rope_fwd", case)

    def kernel(table_dtype):
        return tuple(y.float() for y in OPS["rope_fwd"].torch_call(q, k, cos.to(table_dtype).float(),
                                                                    sin.to(table_dtype).float(), **options))

    assert compare_all(op, kernel(torch.float32), refs) is None
    assert worst(op, kernel(torch.bfloat16), refs) >= 2


# ---- residual add and rms_norm forward: squares in float32 against squares in 16 bits ----

@pytest.mark.parametrize("n", [128, 4099])
def test_add_rms_norm_forward_bound(n):
    # rms only: torch's CPU layer_norm returns 16-bit statistics, where CUDA's are float32
    op, (x, residual, w), _, refs = setup("add_rms_norm_fwd", Case(63, n, torch.bfloat16))
    s = x + residual

    def kernel(square_dtype):
        r = (blocked_sum((s.float() ** 2).to(square_dtype), torch.float32)[:, None] / n + 1e-5).rsqrt()
        return s, (s.float() * r * w.float()).to(s.dtype), r

    assert compare_all(op, kernel(torch.float32), refs) is None
    assert worst(op, kernel(torch.bfloat16), refs) >= 2


# ---- residual add and layer_norm forward: squares in float32 against squares in 16 bits ----

@pytest.mark.skipif(not torch.cuda.is_available(), reason="torch's CPU layer_norm returns 16-bit statistics")
@pytest.mark.parametrize("n", [128, 4099])
def test_add_layer_norm_forward_bound(n):
    op, (x, residual, w, b), _, refs = setup("add_layer_norm_fwd", Case(63, n, torch.bfloat16), "cuda")
    s = x + residual

    def kernel(square_dtype):
        mu = blocked_sum(s, torch.float32)[:, None] / n
        var = blocked_sum(((s.float() - mu) ** 2).to(square_dtype), torch.float32)[:, None] / n
        r = (var + 1e-5).rsqrt()
        return s, ((s.float() - mu) * r * w.float() + b.float()).to(s.dtype), mu, r

    assert compare_all(op, kernel(torch.float32), refs) is None
    assert worst(op, kernel(torch.bfloat16), refs) >= 2


# ---- residual add and norm backward: the row sums in float32 against bfloat16 ----

@pytest.mark.parametrize("kind", ["layer", pytest.param("rms", marks=pytest.mark.skipif(
    not torch.cuda.is_available(), reason="torch has no CPU kernel for rms_norm's backward"))])
def test_add_norm_backward_bound(kind):
    device = "cuda" if kind == "rms" else "cpu"
    op, (dy, ds, s, w, *stats), _, refs = setup(f"add_{kind}_norm_bwd", Case(63, 4099, torch.float32, values="wide"), device)
    mu, r = stats if kind == "layer" else (torch.zeros_like(stats[0]), stats[0])

    def kernel(sum_dtype):
        c0 = blocked_sum(w * dy, sum_dtype)[:, None] / s.shape[1] if kind == "layer" else 0.0
        c1 = blocked_sum(w * dy * s, sum_dtype)[:, None] / s.shape[1]
        dx = r * (w * dy - c0 - (s - mu) * r * r * (c1 - mu * c0)) + ds
        cols = [dy * (s - mu) * r] + ([dy] if kind == "layer" else [])  # dw, and db for layer
        return (dx, *(blocked_sum(t.t(), sum_dtype) for t in cols))

    assert compare_all(op, kernel(torch.float32), refs) is None
    assert worst(op, kernel(torch.bfloat16), refs) >= 2


# ---- AdamW: float32 moments against moments kept in bfloat16 ----

def adamw_kernel(xs, state_dtype, lr, beta1, beta2, eps, weight_decay, step):
    params, grads, exp_avgs, exp_avg_sqs = lists(xs)
    out_p, out_m, out_v = [], [], []
    for p, g, m, v in zip(params, grads, exp_avgs, exp_avg_sqs):
        p32, g = p.float(), g.float()
        p32 = p32 - lr * weight_decay * p32
        m = (beta1 * m + (1 - beta1) * g).to(state_dtype).float()
        v = (beta2 * v + (1 - beta2) * g * g).to(state_dtype).float()
        p32 = p32 - lr / (1 - beta1**step) * m / (v.sqrt() / (1 - beta2**step) ** 0.5 + eps)
        out_p.append(p32.to(p.dtype))
        out_m.append(m)
        out_v.append(v)
    return tuple(out_p + out_m + out_v)


@pytest.mark.parametrize("dtype", [torch.bfloat16, torch.float32])
def test_adamw_bound(dtype):
    op, xs, options, refs = setup("adamw", adamw_case((1000, 37, 4099), dtype))
    assert compare_all(op, adamw_kernel(xs, torch.float32, **options), refs) is None
    assert worst(op, adamw_kernel(xs, torch.bfloat16, **options), refs) >= 2


@pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")
def test_adamw_holds_over_steps():
    """Five steps of the kernel, each checked against torch.optim.AdamW in float64 from the
    same state, the kernel's state after the step before. Each step is also taken in place, as
    an optimizer takes it, and must give the same bits."""
    op = OPS["adamw"]
    for dtype in (torch.bfloat16, torch.float32):
        case = adamw_case((1000, 37, 4099, 65536), dtype, step=1)
        xs = op.make_inputs(case, torch.Generator("cuda").manual_seed(0))
        n = len(case.shape)
        for step in range(1, 6):
            options = op.options(case) | {"step": step}
            fn = op.build(*xs, **options)
            assert check(op, fn, xs, options) is None, f"{dtype} step {step}"
            out = op.make_out(*xs, **options)
            fn(*xs, out=out)
            fn(*xs, out=xs[:n] + xs[2 * n:])  # the parameters and moments, written over
            assert all(torch.equal(a, b) for a, b in zip(out, xs[:n] + xs[2 * n:])), f"{dtype} step {step} in place"
