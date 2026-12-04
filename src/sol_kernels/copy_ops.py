"""Torch copies, layout changes and indexing written as pieces for copy_builder.

Each entry is the op's name, its pieces and the torch call it must match. pieces(*tensors,
**options) gets the call's inputs and then its output, in torch's layout (meta tensors are fine),
and returns the list of Piece that writes the output. sol_eval.ops turns each entry into an op the
harness checks and times.

Duplicate indices: gather, index_select, take_along_dim and embedding only read, so duplicates
are fine. scatter writes, and where two elements of src land on the same place, which one wins is
undefined, as torch documents for scatter; the cases use indices without duplicates.
"""

from collections.abc import Callable
from dataclasses import dataclass
from itertools import product
from math import prod

import torch
import torch.nn.functional as F

from sol_kernels.copy import Piece, View


@dataclass(frozen=True)
class CopyOp:
    name: str
    pieces: Callable      # (*inputs, out, **options) -> list of Piece
    torch_call: Callable  # (*inputs, **options) -> torch's result


def whole(t, k):
    """All of tensor k, as torch lays it out."""
    return View(k, 0, tuple(t.stride()))


def without(strides, dim):
    """strides with the one along dim set to 0: that coordinate comes from an index."""
    return tuple(0 if d == dim else s for d, s in enumerate(strides))


def contiguous(x, out):
    return [Piece(tuple(x.shape), whole(x, 0), whole(out, 1))]


def cat(*ts, dim):
    """Each input into its slice of the output."""
    *xs, out = ts
    pieces, start = [], 0
    for k, x in enumerate(xs):
        pieces.append(Piece(tuple(x.shape), whole(x, k), View(len(xs), start * out.stride(dim), tuple(out.stride()))))
        start += x.shape[dim]
    return pieces


def stack(*ts, dim):
    *xs, out = ts
    dim %= out.dim()
    strides = tuple(s for d, s in enumerate(out.stride()) if d != dim)
    return [Piece(tuple(x.shape), whole(x, k), View(len(xs), k * out.stride(dim), strides)) for k, x in enumerate(xs)]


def expand_copy(x, out, size):
    return [Piece(tuple(out.shape), View(0, 0, tuple(x.expand(size).stride())), whole(out, 1))]


def repeat(x, out, repeats):
    """out viewed as (r0, n0, r1, n1, ...), and x broadcast along each r."""
    xs = (1,) * (len(repeats) - x.dim()) + tuple(x.shape)
    x_st = (0,) * (len(repeats) - x.dim()) + tuple(x.stride())
    shape, src, dst = [], [], []
    for r, n, s, S in zip(repeats, xs, x_st, out.stride()):
        shape += [r, n]
        src += [0, s]
        dst += [n * S, S]
    return [Piece(tuple(shape), View(0, 0, tuple(src)), View(1, 0, tuple(dst)))]


def flip(x, out, dims):
    dims = [d % x.dim() for d in dims]
    offset = sum((x.shape[d] - 1) * x.stride(d) for d in dims)
    strides = tuple(-s if d in dims else s for d, s in enumerate(x.stride()))
    return [Piece(tuple(x.shape), View(0, offset, strides), whole(out, 1))]


def flat_boxes(shape, a, b) -> list:
    """The boxes, as (start, lengths) per dim, that cover elements a to b - 1 of shape in
    row-major order: at most two per dim."""
    if a >= b:
        return []
    if not shape:
        return [((), ())]
    inner = prod(shape[1:])
    (i0, r0), (i1, r1) = divmod(a, inner), divmod(b, inner)
    if i0 == i1:
        return [((i0, *s), (1, *n)) for s, n in flat_boxes(shape[1:], r0, r1)]
    boxes = []
    if r0:
        boxes += [((i0, *s), (1, *n)) for s, n in flat_boxes(shape[1:], r0, inner)]
        i0 += 1
    if i1 > i0:
        boxes.append(((i0,) + (0,) * (len(shape) - 1), (i1 - i0, *shape[1:])))
    if r1:
        boxes += [((i1, *s), (1, *n)) for s, n in flat_boxes(shape[1:], 0, r1)]
    return boxes


def roll(x, out, shifts, dims):
    """For each rolled dim, out[k:] = x[:n - k] and out[:k] = x[n - k:], for k = shift mod n.
    Rolling several dims writes every combination of those ranges. Without dims, torch rolls the
    flattened tensor into a contiguous result: x's elements in row-major order from 0 to n - k
    go to k onward, and the rest to the start, each range as the boxes of x's shape it covers."""
    if dims is None and x.dim() == 0:
        return roll(x.view(1), out.view(1), shifts, None)
    if dims is None:
        assert out.is_contiguous()
        n = x.numel()
        shift = (shifts if isinstance(shifts, int) else sum(shifts)) % max(n, 1)
        flat = [prod(x.shape[d + 1:]) for d in range(x.dim())]
        pieces = []
        for a, b, move in ((0, n - shift, shift), (n - shift, n, shift - n)):
            for start, lengths in flat_boxes(tuple(x.shape), a, b):
                src = sum(c * s for c, s in zip(start, x.stride()))
                dst = sum(c * s for c, s in zip(start, flat)) + move
                pieces.append(Piece(lengths, View(0, src, tuple(x.stride())), View(1, dst, tuple(flat))))
        return pieces
    ranges = []  # per dim, (length, src start, dst start) of each range
    for d in range(x.dim()):
        n = x.shape[d]
        k = sum(s for s, e in zip(shifts, dims) if e % x.dim() == d) % max(n, 1)
        ranges.append([(n - k, 0, k), (k, n - k, 0)] if k else [(n, 0, 0)])
    pieces = []
    for combo in product(*ranges):
        shape = tuple(length for length, _, _ in combo)
        src = sum(start * s for (_, start, _), s in zip(combo, x.stride()))
        dst = sum(start * s for (_, _, start), s in zip(combo, out.stride()))
        pieces.append(Piece(shape, View(0, src, tuple(x.stride())), View(1, dst, tuple(out.stride()))))
    return pieces


def index_select(x, index, out, dim):
    dim %= max(x.dim(), 1)
    idx = tuple(index.stride(0) if d == dim else 0 for d in range(x.dim()))
    return [Piece(tuple(out.shape), View(0, 0, without(x.stride(), dim)), whole(out, 2), View(1, 0, idx),
                  bound=x.shape[dim], dim_stride=x.stride(dim))]


def gather(x, index, out, dim, wrap=False):
    dim %= max(x.dim(), 1)
    return [Piece(tuple(out.shape), View(0, 0, without(x.stride(), dim)), whole(out, 2), whole(index, 1),
                  bound=x.shape[dim], dim_stride=x.stride(dim), wrap=wrap)]


def take_along_dim(x, indices, out, dim):
    """gather on x and indices broadcast to the output's shape, except along dim; every index is
    taken modulo x's size along dim, as torch's take_along_dim does, so none is out of range."""
    dim %= x.dim()
    shape = list(out.shape)
    shape[dim] = x.shape[dim]
    return gather(x.expand(shape), indices.expand(out.shape), out, dim, wrap=True)


def embedding(indices, weight, out):
    """out[..., :] = weight[indices[...], :]"""
    src = (0,) * indices.dim() + (weight.stride(1),)
    idx = tuple(indices.stride()) + (0,)
    return [Piece(tuple(out.shape), View(1, 0, src), whole(out, 2), View(0, 0, idx), bound=weight.shape[0],
                  dim_stride=weight.stride(0))]


def scatter(x, index, src, out, dim):
    """out = x, then out at index along dim = src, over index's shape."""
    dim %= max(x.dim(), 1)
    return [
        Piece(tuple(x.shape), whole(x, 0), whole(out, 3)),
        Piece(tuple(index.shape), whole(src, 2), View(3, 0, without(out.stride(), dim)), whole(index, 1),
              indexed="dst", bound=out.shape[dim], dim_stride=out.stride(dim)),
    ]


COPY_OPS = [
    CopyOp("contiguous", contiguous, lambda x: x.contiguous()),
    CopyOp("cat", cat, lambda *xs, dim: torch.cat(xs, dim)),
    CopyOp("stack", stack, lambda *xs, dim: torch.stack(xs, dim)),
    CopyOp("expand_copy", expand_copy, lambda x, size: x.expand(size).contiguous()),
    CopyOp("repeat", repeat, lambda x, repeats: x.repeat(repeats)),
    CopyOp("flip", flip, lambda x, dims: torch.flip(x, dims)),
    CopyOp("roll", roll, lambda x, shifts, dims: torch.roll(x, shifts, dims)),
    CopyOp("index_select", index_select, lambda x, index, dim: torch.index_select(x, dim, index)),
    CopyOp("gather", gather, lambda x, index, dim: torch.gather(x, dim, index)),
    CopyOp("take_along_dim", take_along_dim, lambda x, indices, dim: torch.take_along_dim(x, indices, dim)),
    CopyOp("embedding", embedding, lambda indices, weight: F.embedding(indices, weight)),
    CopyOp("scatter", scatter, lambda x, index, src, dim: torch.scatter(x, dim, index, src)),
]
