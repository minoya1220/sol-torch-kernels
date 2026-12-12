"""A forward and backward step through torch.autograd.Function, each pass on this repo's
kernels, checked end to end against float64 autograd under each op's error rule. These
Functions are test helpers only: they are not registered with torch. Needs a GPU."""

import pytest
import torch

from sol_eval.cases import AttentionCase, Case, make_attention_inputs
from sol_eval.check import compare
from sol_eval.ops import OPS
from sol_kernels.attention_bwd import attention_bwd_builder
from sol_kernels.attention_fwd import attention_fwd_builder

pytestmark = pytest.mark.skipif(not torch.cuda.is_available(), reason="needs a GPU")


class Attention(torch.autograd.Function):
    @staticmethod
    def forward(ctx, q, k, v, is_causal, scale):
        o = torch.empty_like(q)
        lse = torch.empty(q.shape[:3], dtype=torch.float32, device=q.device)
        attention_fwd_builder(q, k, v, is_causal=is_causal, scale=scale)(q, k, v, out=o, lse=lse)
        ctx.save_for_backward(q, k, v, o, lse)
        ctx.options = {"is_causal": is_causal, "scale": scale}
        return o

    @staticmethod
    def backward(ctx, do):
        q, k, v, o, lse = ctx.saved_tensors
        do = do.contiguous()
        grads = (torch.empty_like(q), torch.empty_like(k), torch.empty_like(v))
        attention_bwd_builder(q, k, v, o, do, lse, **ctx.options)(q, k, v, o, do, lse, out=grads)
        return *grads, None, None


class Norm(torch.autograd.Function):
    """layer_norm (with a bias) or rms_norm (without) over the last dim."""

    @staticmethod
    def forward(ctx, x, w, b):
        params = (w,) if b is None else (w, b)
        name = "rms_norm" if b is None else "layer_norm"
        out = OPS[name].make_out(x, *params)
        OPS[name].build(x, *params)(x, *params, out=out)
        ctx.save_for_backward(x, *params, *out[1:])
        ctx.name = name
        return out[0]

    @staticmethod
    def backward(ctx, dy):
        op = OPS[ctx.name + "_bwd"]
        xs = (dy.contiguous(), *ctx.saved_tensors)
        grads = op.make_out(*xs)
        op.build(*xs)(*xs, out=grads)
        return grads if ctx.name == "layer_norm" else (*grads, None)


@pytest.mark.parametrize("causal", (False, True))
@pytest.mark.parametrize("head_dim", (64, 128))
def test_attention_step(causal, head_dim):
    case = AttentionCase(2, 8, 2, 300, 300, head_dim, torch.bfloat16, causal)
    q, k, v = make_attention_inputs(case, torch.Generator("cuda").manual_seed(0))
    do = torch.randn(q.shape, generator=torch.Generator("cuda").manual_seed(1), device="cuda").to(q.dtype)

    def grads(fn):
        xs = [t.detach().requires_grad_() for t in (q, k, v)]
        (fn(*xs) * do).sum().backward()
        return [t.grad for t in xs]

    ours = grads(lambda q, k, v: Attention.apply(q, k, v, causal, None))
    theirs = grads(lambda q, k, v: torch.nn.functional.scaled_dot_product_attention(q, k, v, is_causal=causal,
                                                                                    enable_gqa=True))
    # the sizes take D from the O our forward saved, as our backward does
    o = torch.empty_like(q)
    lse = torch.empty(q.shape[:3], dtype=torch.float32, device="cuda")
    attention_fwd_builder(q, k, v, is_causal=causal, scale=None)(q, k, v, out=o, lse=lse)
    op, options = OPS["attention_bwd"], {"is_causal": causal, "scale": None}
    refs = op.ref64(q, k, v, o, do, lse, **options)
    sizes = op.sum_size(q, k, v, o, do, lse, **options)
    for y, t, r, s in zip(ours, theirs, refs, sizes):
        assert compare(y, t, r, "rss_scaled", s) is None


# 4099 columns take a team of 512 threads to a row, a block of its own; 1021 a team of 64,
# four to a block, which once read each other's row sums
@pytest.mark.parametrize("cols", (4099, 1021))
@pytest.mark.parametrize("name", ("layer_norm", "rms_norm"))
def test_norm_step(name, cols):
    x, *params = OPS[name].make_inputs(Case(257, cols, torch.bfloat16), torch.Generator("cuda").manual_seed(0))
    dy = torch.randn(x.shape, generator=torch.Generator("cuda").manual_seed(1), device="cuda").to(x.dtype)

    def grads(fn):
        xs = [t.detach().requires_grad_() for t in (x, *params)]
        (fn(*xs) * dy).sum().backward()
        return [t.grad for t in xs]

    ours = grads(lambda x, w, b=None: Norm.apply(x, w, b))
    if name == "layer_norm":
        theirs = grads(lambda x, w, b: torch.nn.functional.layer_norm(x, x.shape[-1:], w, b, 1e-5))
    else:
        theirs = grads(lambda x, w: torch.nn.functional.rms_norm(x, x.shape[-1:], w, 1e-5))
    # the reference and the sizes from the statistics our forward saved
    fwd = OPS[name]
    stats = fwd.make_out(x, *params)
    fwd.build(x, *params)(x, *params, out=stats)
    bwd = OPS[name + "_bwd"]
    xs = (dy, x, *params, *stats[1:])
    for y, t, r, s in zip(ours, theirs, bwd.ref64(*xs), bwd.sum_size(*xs)):
        assert compare(y, t, r, "sum_scaled", s) is None
