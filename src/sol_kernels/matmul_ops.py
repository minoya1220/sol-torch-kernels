"""Torch's matmul ops as views onto gemm_builder's one form, out = epilogue(a @ b, *extras),
with a (L, M, K), b (L, K, N) and out (L, M, N).

Each entry gives torch's call without its activation, the activation if any, whether the call
takes alpha and beta, and how its inputs and output view as that form. sol_eval.ops turns each
entry into an op the harness checks and times.
"""

from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache

import cutlass.cute as cute
import torch
import torch.nn.functional as F
from cutlass import Float32

from sol_kernels.elementwise_ops import ELEMENTWISE_OPS
from sol_kernels.gemm import gemm_builder

ACTIVATIONS = {e.name: e for e in ELEMENTWISE_OPS if e.name in ("relu", "gelu", "silu")}
# the largest |f'(x)| of each activation, by which it can grow an error in its argument
SLOPES = {"relu": 1.0, "gelu": 1.13, "silu": 1.1}
# Faster forms for the epilogue. In elementwise_ops, silu divides with IEEE division, which
# took 10% of linear + bias + silu on the card; rcp.approx is within 1 ulp of float32. gelu's
# erf with fast math took 0.7% off linear + bias + gelu.
EPILOGUE_ACTS = {
    "silu": lambda a: a * cute.arch.rcp_approx(1.0 + cute.math.exp(-a)),
    "gelu": lambda a: a * 0.5 * (1.0 + cute.math.erf(a * 0.7071067811865476, fastmath=True)),
}


@dataclass(frozen=True)
class MatmulOp:
    name: str
    call: Callable      # torch's call without the activation, (*inputs, **options) -> result
    inputs: Callable    # (a, b, c) -> the call's inputs, from the product's operands a (.., M, K)
                        # and b (.., K, N) and the added term c
    views: Callable     # (*inputs, out) -> a, b, the terms the epilogue adds, out, as gemm_builder takes them
    batch: str          # "none": 2-D operands; "own": a and b are stacks; "shared": a may be a stack, b is one matrix
    c_layouts: tuple = ()  # the shapes the added term may take (see sol_eval.cases); none if it adds none
    act: str | None = None
    scaled: bool = False  # the call takes alpha and beta

    def torch_call(self, *xs, **options):
        y = self.call(*xs, **options)
        return y if self.act is None else ACTIVATIONS[self.act].torch_fn(y)


def stack(x: torch.Tensor, b: torch.Tensor) -> tuple:
    """x (rows, K) or (L, rows, K) times one shared b (K, N), as (L, M, K) and (L, K, N). When x's
    rows merge across the batch, the stack is one tall matrix, as torch.matmul folds it;
    otherwise b repeats along the batch with stride 0."""
    if x.dim() == 2:
        return x[None], b[None]
    try:
        return x.view(1, -1, x.shape[-1]), b[None]
    except RuntimeError:
        return x, b.expand(x.shape[0], *b.shape)


def matmul_views(a, b, out):
    if b.dim() == 1:  # times a vector: a matrix of one column
        b, out = b[:, None], out[..., None]
    a3, b3 = stack(a, b)
    return a3, b3, (), out.view(a3.shape[0], -1, out.shape[-1])


def linear_views(x, w, bias=None, *, out):
    a3, b3 = stack(x, w.t())
    return a3, b3, () if bias is None else (bias,), out.view(a3.shape[0], -1, out.shape[-1])


def matmul_inputs(a, b, c):
    # an N of 1 goes in as a vector, so that matmul runs as torch.mv
    return a, b[:, 0] if b.dim() == 2 and b.shape[1] == 1 else b


ADDED = ("matrix", "row", "column")
MATMUL_OPS = [
    MatmulOp("mm", torch.mm, lambda a, b, c: (a, b), lambda a, b, out: (a[None], b[None], (), out[None]), "none"),
    MatmulOp("bmm", torch.bmm, lambda a, b, c: (a, b), lambda a, b, out: (a, b, (), out), "own"),
    MatmulOp("matmul", torch.matmul, matmul_inputs, matmul_views, "shared"),
    MatmulOp("addmm", torch.addmm, lambda a, b, c: (c, a, b), lambda c, a, b, out: (a[None], b[None], (c,), out[None]),
             "none", ADDED, scaled=True),
    MatmulOp("baddbmm", torch.baddbmm, lambda a, b, c: (c, a, b), lambda c, a, b, out: (a, b, (c,), out), "own", ADDED,
             scaled=True),
    MatmulOp("linear", F.linear, lambda a, b, c: (a, b.mT), linear_views, "shared"),
] + [MatmulOp(f"linear_bias_{act}" if act else "linear_bias", F.linear, lambda a, b, c: (a, b.mT, c), linear_views,
              "shared", ("row",), act=act) for act in (None, *ACTIVATIONS)]


@lru_cache(maxsize=None)
def epilogue(alpha: float, beta: float, adds: bool, act: str | None) -> Callable | None:
    """f(acc, *extras) -> act(alpha * acc + beta * extra), where extra is the added term if
    adds; None where that is acc itself. alpha and beta are compile-time constants, so each
    value compiles its own kernel."""
    if alpha == 1 and not adds and act is None:
        return None
    f = EPILOGUE_ACTS.get(act, ACTIVATIONS[act].f) if act else None

    def apply(acc, *extras):
        y = acc if alpha == 1 else acc * Float32(alpha)
        if adds:
            y = y + (extras[0] if beta == 1 else extras[0] * Float32(beta))
        return y if f is None else f(y)

    return apply


def matmul_builder(m: MatmulOp, *inputs: torch.Tensor, alpha: float = 1.0, beta: float = 1.0) -> Callable:
    """The kernel for m on inputs. Returns fn(*inputs, out=)."""
    out_like = m.torch_call(*(x.to("meta") for x in inputs), **scales(m, alpha, beta))
    a, b, extras, out = m.views(*inputs, out=out_like)
    if beta == 0:  # torch ignores the added term then, even where it is NaN
        extras = ()
    fn = gemm_builder(a, b, *extras, out_like=out, epilogue=epilogue(alpha, beta, bool(extras), m.act))

    def kernel_wrapper(*xs, out):
        a, b, extras, out_view = m.views(*xs, out=out)
        fn(a, b, *(extras if beta != 0 else ()), out=out_view)
        return out

    return kernel_wrapper


def scales(m: MatmulOp, alpha: float, beta: float) -> dict:
    return {"alpha": alpha, "beta": beta} if m.scaled else {}
