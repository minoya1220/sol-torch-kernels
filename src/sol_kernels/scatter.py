"""scatter_add, scatter_reduce and the embedding backward: reductions into the places an index
names, which elements from anywhere in src may share.

Each runs as up to three steps, all on the current stream:

1. A float32 workspace W of the output's layout (the output itself when that is float32) starts
   as self, or as the reduction's identity where there is no self (the embedding backward) or
   self is left out (include_self=False). A float32 count C, kept for mean and where self is
   left out, starts at 1 or 0.
2. A copy piece with an index on the dst side reduces every src element into W at its place
   with an atomic, and one with reduce="count" adds 1 to C there (sol_kernels/copy.py).
3. An elementwise pass writes the output: W rounded to the output's dtype, divided by C for
   mean, and self where nothing landed if self is left out. It is skipped when W is the output
   and nothing is left to do.

The order in which the atomics land is up to the card, so a sum or product over duplicate
indices can round differently from run to run; torch's CUDA scatter_add and embedding backward
do the same by default. torch.use_deterministic_algorithms(True) makes torch's results the same
from run to run (or makes scatter_reduce raise); these kernels cannot promise that, so they raise
then.
"""

from collections.abc import Callable

import cutlass
import torch
from cutlass import Float32

from sol_kernels.copy import Piece, View, piece_launcher
from sol_kernels.elementwise import elementwise_builder

IDENTITY = {"sum": 0.0, "mean": 0.0, "prod": 1.0, "amax": -float("inf"), "amin": float("inf")}
ATOMIC = {"sum": "add", "mean": "add", "prod": "mul", "amax": "max", "amin": "min"}


def select(cond, a, b):
    return Float32(cutlass.select_(cond, Float32(a), Float32(b)))


def same(a):
    return a


def reduce_builder(inputs_like: tuple, out_like: torch.Tensor, scatter_piece: Callable, reduce: str,
                   include_self: bool) -> Callable:
    """The steps above for a call whose inputs are laid out like inputs_like (self first, if the
    op has one; include_self is None if it has none). scatter_piece(w, k) gives the piece that reduces src into W, laid out like w and
    at position k of the tensors the pieces see: the inputs, out, W, C and a tensor of constants."""
    n = len(inputs_like)
    device = inputs_like[0].device
    fp32_out = out_like.dtype == torch.float32
    shape, strides = tuple(out_like.shape), tuple(out_like.stride())
    W = None if fp32_out else torch.empty_strided(shape, strides, dtype=torch.float32, device=device)
    counted = reduce == "mean" or include_self is False
    C = torch.empty_strided(shape, strides, dtype=torch.float32, device=device) if counted else None
    constants = torch.tensor([IDENTITY[reduce], 0.0, 1.0], dtype=torch.float32, device=device)
    i_w, i_c, i_k = (n if fp32_out else n + 1), n + 2, n + 3
    w_like = out_like if fp32_out else W
    tensors_like = (*inputs_like, out_like, W, C, constants)
    if out_like.numel() == 0:
        return lambda *xs, out: out

    def fill(k, target):  # target, all of it, set to constant k
        return piece_launcher(Piece(shape, View(i_k, k, (0,) * len(shape)), View(target, 0, strides)), tensors_like)

    start, fills = None, []
    if include_self:
        if fp32_out:  # self is float32 too: copy it in
            fills.append(piece_launcher(Piece(shape, View(0, 0, tuple(inputs_like[0].stride())), View(i_w, 0, strides)),
                                        tensors_like))
        else:
            start = elementwise_builder(same, inputs_like[0], out_like=W, common_dtype=torch.float32)
    else:
        fills.append(fill(0, i_w))
    if counted:
        fills.append(fill(2 if include_self else 1, i_c))

    piece = scatter_piece(w_like, i_w)
    scatters = []
    if 0 not in piece.shape:
        scatters.append(piece_launcher(piece, tensors_like))
        if counted:
            count = Piece(piece.shape, piece.src, View(i_c, 0, piece.dst.strides), piece.index, "dst", piece.bound,
                          piece.dim_stride, reduce="count")
            scatters.append(piece_launcher(count, tensors_like))

    end, end_inputs = None, ()
    if reduce == "mean":
        end = elementwise_builder(lambda w, c, x: select(c > 0.0, w / c, x), w_like, C, inputs_like[0],
                                  out_like=out_like, common_dtype=torch.float32)
        end_inputs = ("w", "c", "x")
    elif include_self is False:
        end = elementwise_builder(lambda w, c, x: select(c > 0.0, w, x), w_like, C, inputs_like[0],
                                  out_like=out_like, common_dtype=torch.float32)
        end_inputs = ("w", "c", "x")
    elif not fp32_out:
        end = elementwise_builder(same, W, out_like=out_like, common_dtype=torch.float32)
        end_inputs = ("w",)

    def kernel_wrapper(*xs: torch.Tensor, out: torch.Tensor) -> torch.Tensor:
        if torch.are_deterministic_algorithms_enabled():
            raise RuntimeError("these scatter reductions use atomics, which are not deterministic")
        w = out if fp32_out else W
        ts = (*xs, out, W, C, constants)
        if start is not None:
            start(xs[0], out=w)
        for launch in fills + scatters:
            launch(ts)
        if end is not None:
            end(*({"w": w, "c": C, "x": xs[0]}[k] for k in end_inputs), out=out)
        return out

    return kernel_wrapper


def scatter_reduce_builder(x: torch.Tensor, index: torch.Tensor, src: torch.Tensor, *, dim: int, reduce: str,
                           include_self: bool = True) -> Callable:
    """torch.scatter_reduce(x, dim, index, src, reduce, include_self=include_self) as
    fn(x, index, src, out=). scatter_add is reduce="sum"."""
    dim %= x.dim()

    def piece(w, k):
        strides = tuple(0 if d == dim else s for d, s in enumerate(w.stride()))
        return Piece(tuple(index.shape), View(2, 0, tuple(src.stride())), View(k, 0, strides),
                     View(1, 0, tuple(index.stride())), "dst", x.shape[dim], w.stride(dim), reduce=ATOMIC[reduce])

    out_like = torch.scatter_reduce(x.to("meta"), dim, index.to("meta"), src.to("meta"), reduce,
                                    include_self=include_self)  # laid out as torch lays out its result
    return reduce_builder((x, index, src), out_like, piece, reduce, include_self)


def embedding_backward_builder(grad: torch.Tensor, indices: torch.Tensor, num_weights: int) -> Callable:
    """The gradient of F.embedding(indices, weight) with respect to weight, from the gradient of
    its output: fn(grad, indices, out=) adds each row of grad into the row of out its index
    names, and leaves 0 in the rows no index names."""
    out_like = torch.empty(num_weights, grad.shape[-1], dtype=grad.dtype, device="meta")

    def piece(w, k):
        return Piece(tuple(grad.shape), View(0, 0, tuple(grad.stride())),
                     View(k, 0, (0,) * indices.dim() + (w.stride(1),)),
                     View(1, 0, tuple(indices.stride()) + (0,)), "dst", num_weights, w.stride(0), reduce="add")

    return reduce_builder((grad, indices), out_like, piece, "sum", None)
