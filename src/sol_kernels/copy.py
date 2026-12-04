"""Copies between any two layouts: each element moves as raw bits, so a dtype of 1, 2, 4 or 8
bytes copies exactly, NaN payloads and all.

An op (sol_kernels/copy_ops.py) is a list of pieces. A piece copies a src view into a dst view of
the same shape. A view is one of the call's tensors (inputs first, then the output), an offset
from its first element and a stride per dim, all in elements; a stride may be negative (flip) or
0 (expand). cat writes each input into a slice of the output, roll writes two ranges per rolled
dim, and so on. The pieces launch in order on the current stream.

A piece may also take one coordinate from an index tensor: along one dim, the coordinate on the
src side (gather, index_select, embedding) or on the dst side (scatter) is read from an int64
tensor that broadcasts to the piece's shape. That side's view has stride 0 along the dim,
and the kernel adds index * the dim's stride. An index outside [0, n) traps the kernel, as
torch's CUDA kernels fail a device assert, except in take_along_dim, where torch takes every
index modulo n.

A piece may instead reduce into a float32 dst (scatter_add, scatter_reduce, the embedding
backward): each src element, widened to float32, is added to its dst element with an atomic add,
or merged with a compare-and-swap loop for prod, amax and amin; "count" adds 1. Which src element
lands first is up to the card, so sums and products of duplicate indices round in varying order,
as torch's CUDA scatter_add does by default.

Dims of size 1 are dropped and neighbouring dims that every view walks as one are merged, as in
the elementwise builder. Then one of two paths:

- rows: each thread copies a window of `vec` elements along the dim where the dst has stride 1,
  aligned in the dst, as the elementwise kernel does. A window inside the row loads one vector
  where the src has stride 1 and is aligned there, one vector reversed where it has stride -1
  (flip), one element for a broadcast, and element by element otherwise. A per-row index is
  read once per window.
- tile, when the src has stride 1 along a different dim than the dst (a transpose or permute)
  and there is no index: a block copies a TILE x TILE tile through shared memory, reading along
  the src's stride-1 dim and writing along the dst's, so that both sides are coalesced.

Shapes, strides and addresses are run-time arguments; a compile serves every piece with the same
element size, path, static steps and number of merged dims.
"""

from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from math import prod

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Int32, Int64
from cutlass.cute.runtime import make_ptr

from sol_kernels.cute_utils import atomic_apply, trap
from sol_kernels.elementwise import CUTE_DTYPES, VECTOR_BYTES, merge_dims

THREADS = 256
TILE = 32  # a tile is TILE x TILE elements, copied by THREADS threads
MIN_TILE_SIDE = 8  # below this along either dim, a tile would be mostly empty: use rows
RAW = {1: cutlass.Uint8, 2: cutlass.Uint16, 4: cutlass.Uint32, 8: cutlass.Uint64}
INDEX_TYPES = {torch.int64: Int64}


@dataclass(frozen=True)
class View:
    tensor: int    # position in the call: the inputs, then the output
    offset: int    # elements from the tensor's first element
    strides: tuple


@dataclass(frozen=True)
class Piece:
    shape: tuple
    src: View
    dst: View
    index: View | None = None  # an int64 tensor that broadcasts to shape
    indexed: str = "src"       # the side whose coordinate along the dim comes from index
    bound: int = 0             # the dim's size on that side; an index must lie in [0, bound)
    dim_stride: int = 0        # that side's stride along the dim
    wrap: bool = False         # take every index modulo bound, as take_along_dim does
    reduce: str | None = None  # None to copy; else "add", "mul", "max", "min" or "count" into a float32 dst


@cute.jit
def index_offset(k, bound: Int32, dim_stride: Int32, wrap: cutlass.Constexpr):
    """The element offset of index k along a dim of `bound` elements; traps if k is out of range,
    or with wrap takes k modulo bound, as torch's % does (a result in [0, bound))."""
    if cutlass.const_expr(wrap):
        if bound > 0:
            k = k % Int64(bound)
            if k < 0:
                k = k + Int64(bound)
    if (k < 0) | (k >= bound):
        trap()
    return Int32(k) * dim_stride


def fmax(a, b):  # torch's amax of a NaN is NaN
    return cute.math.max(a, b, propagate_nan=True)


def fmin(a, b):
    return cute.math.min(a, b, propagate_nan=True)


MERGES = {"mul": lambda a, b: a * b, "max": fmax, "min": fmin}


@lru_cache(maxsize=None)
def compile_rows(size: int, index_type, indexed: str, src_step, dst_step, idx_step, wrap: bool, n_outer: int,
                 vec: int, reduce: str | None = None, src_dtype: torch.dtype | None = None):
    """The rows kernel for one variant. src_step and dst_step are the views' strides along the
    row where they are static (src: 0, 1 or -1; dst: 1), else None; idx_step is 0 for one index
    per row, None for one per element, and unused without an index. A reducing piece gives
    reduce and the src's dtype, and runs with vec = 1."""
    T = RAW[size]
    T_src, T_dst = (T, T) if reduce is None else (CUTE_DTYPES[src_dtype], cutlass.Float32)
    has_index = index_type is not None
    per_element = has_index and idx_step is None

    @cute.jit
    def load(p):
        return cute.make_tensor(p, cute.make_layout(1))[0]

    @cute.jit
    def store(p, v):
        cute.make_tensor(p, cute.make_layout(1))[0] = v

    @cute.kernel
    def kernel(p_src: cute.Pointer, p_dst: cute.Pointer, p_idx: cute.Pointer, row_len: Int32, windows: Int32,
               n_threads: Int32, outer_shape: tuple, outer_strides: tuple, row_strides: tuple, bound: Int32,
               dim_stride: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        t = bidx * THREADS + tidx
        if t < n_threads:
            row = t // windows
            src = p_src + cute.make_layout(outer_shape, stride=outer_strides[0])(row)
            dst = p_dst + cute.make_layout(outer_shape, stride=outer_strides[1])(row)
            idx = p_idx + cute.make_layout(outer_shape, stride=outer_strides[2])(row)
            s_step = row_strides[0] if src_step is None else src_step
            d_step = row_strides[1] if dst_step is None else dst_step
            if cutlass.const_expr(has_index and not per_element):
                if cutlass.const_expr(indexed == "src"):
                    src = src + index_offset(load(idx), bound, dim_stride, wrap)
                else:
                    dst = dst + index_offset(load(idx), bound, dim_stride, wrap)
            pos = (t % windows) * vec
            if cutlass.const_expr(vec > 1):
                # shift the windows so that the dst's are aligned; the first may start before the row
                pos -= (dst.toint() // size) % vec

            if cutlass.const_expr(per_element or vec == 1):
                copy_elements(src, dst, idx, pos, row_len, s_step, d_step, row_strides[2], bound, dim_stride)
            elif (pos >= 0) & (pos + vec <= row_len):
                r = cute.make_rmem_tensor(cute.make_layout(vec), T)
                if cutlass.const_expr(src_step == 1):
                    s = src + pos
                    if s.toint() % VECTOR_BYTES == 0:
                        cute.autovec_copy(cute.make_tensor(s.align(VECTOR_BYTES), cute.make_layout(vec)), r)
                    else:
                        cute.autovec_copy(cute.make_tensor(s, cute.make_layout(vec)), r)
                elif cutlass.const_expr(src_step == 0):
                    v = load(src)
                    for i in cutlass.range_constexpr(vec):
                        r[i] = v
                elif cutlass.const_expr(src_step == -1):
                    lo = src - (pos + vec - 1)  # the lowest address of the window's elements
                    rev = cute.make_rmem_tensor(cute.make_layout(vec), T)
                    if lo.toint() % VECTOR_BYTES == 0:
                        cute.autovec_copy(cute.make_tensor(lo.align(VECTOR_BYTES), cute.make_layout(vec)), rev)
                    else:
                        cute.autovec_copy(cute.make_tensor(lo, cute.make_layout(vec)), rev)
                    for i in cutlass.range_constexpr(vec):
                        r[i] = rev[vec - 1 - i]
                else:
                    cute.autovec_copy(cute.make_tensor(src + pos * s_step, cute.make_layout(vec, stride=s_step)), r)
                cute.autovec_copy(r, cute.make_tensor((dst + pos).align(VECTOR_BYTES), cute.make_layout(vec)))
            else:  # a window cut by the row's ends
                copy_elements(src, dst, idx, pos, row_len, s_step, d_step, row_strides[2], bound, dim_stride)

    @cute.jit
    def copy_elements(src, dst, idx, pos, row_len, s_step, d_step, i_step, bound, dim_stride):
        """Copy the window's elements that lie in the row one at a time, each with its own index
        if the index varies along the row."""
        for i in cutlass.range_constexpr(vec):
            if (pos + i >= 0) & (pos + i < row_len):
                s = src + (pos + i) * s_step
                d = dst + (pos + i) * d_step
                if cutlass.const_expr(per_element):
                    off = index_offset(load(idx + (pos + i) * i_step), bound, dim_stride, wrap)
                    if cutlass.const_expr(indexed == "src"):
                        s = s + off
                    else:
                        d = d + off
                if cutlass.const_expr(reduce is None):
                    store(d, load(s))
                elif cutlass.const_expr(reduce == "add"):
                    cute.arch.atomic_add(d, load(s).to(cutlass.Float32))
                elif cutlass.const_expr(reduce == "count"):
                    cute.arch.atomic_add(d, cutlass.Float32(1.0))
                else:
                    atomic_apply(d, load(s).to(cutlass.Float32), MERGES[reduce])

    @cute.jit
    def launch(p_src: cute.Pointer, p_dst: cute.Pointer, p_idx: cute.Pointer, row_len: Int32, windows: Int32,
               n_threads: Int32, outer_shape: tuple, outer_strides: tuple, row_strides: tuple, bound: Int32,
               dim_stride: Int32, stream: cuda.CUstream):
        kernel(p_src, p_dst, p_idx, row_len, windows, n_threads, outer_shape, outer_strides, row_strides, bound,
               dim_stride).launch(grid=((n_threads + THREADS - 1) // THREADS, 1, 1), block=(THREADS, 1, 1),
                                  stream=stream)

    one = Int32(1)
    p_src = make_ptr(T_src, 4096, cute.AddressSpace.gmem, assumed_align=T_src.width // 8)
    p_dst = make_ptr(T_dst, 4096, cute.AddressSpace.gmem, assumed_align=T_dst.width // 8)
    p_idx = make_ptr(index_type or Int64, 4096, cute.AddressSpace.gmem, assumed_align=(index_type or Int64).width // 8)
    return cute.compile(launch, p_src, p_dst, p_idx, one, one, one, (one,) * n_outer, ((one,) * n_outer,) * 3, (one,) * 3,
                        one, one, cuda.CUstream(0))


@lru_cache(maxsize=None)
def compile_tile(size: int, n_batch: int):
    """The tile kernel: a dims (src stride ±1 or any), b dims (dst stride 1), and batch dims."""
    T = RAW[size]
    rows_per_pass = THREADS // TILE

    @cute.kernel
    def kernel(p_src: cute.Pointer, p_dst: cute.Pointer, len_a: Int32, len_b: Int32, tiles_a: Int32,
               tiles_b: Int32, batch_shape: tuple, batch_strides: tuple, src_a: Int32, src_b: Int32,
               dst_a: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        tb, rest = bidx % tiles_b, bidx // tiles_b
        ta, batch = rest % tiles_a, rest // tiles_a
        src = p_src + cute.make_layout(batch_shape, stride=batch_strides[0])(batch)
        dst = p_dst + cute.make_layout(batch_shape, stride=batch_strides[1])(batch)
        a0, b0 = ta * TILE, tb * TILE
        x, y = tidx % TILE, tidx // TILE

        smem = cutlass.memory.SmemAllocator()
        tile = smem.allocate_tensor(T, cute.make_layout((TILE, TILE + 1), stride=(TILE + 1, 1)), byte_alignment=16)
        for k in cutlass.range_constexpr(TILE // rows_per_pass):
            a, b = a0 + x, b0 + y + k * rows_per_pass  # neighbouring lanes read neighbouring src elements
            if (a < len_a) & (b < len_b):
                tile[b - b0, x] = cute.make_tensor(src + a * src_a + b * src_b, cute.make_layout(1))[0]
        cute.arch.sync_threads()
        for k in cutlass.range_constexpr(TILE // rows_per_pass):
            a, b = a0 + y + k * rows_per_pass, b0 + x  # and write neighbouring dst elements
            if (a < len_a) & (b < len_b):
                cute.make_tensor(dst + a * dst_a + b, cute.make_layout(1))[0] = tile[x, a - a0]

    @cute.jit
    def launch(p_src: cute.Pointer, p_dst: cute.Pointer, len_a: Int32, len_b: Int32, tiles_a: Int32,
               tiles_b: Int32, n_blocks: Int32, batch_shape: tuple, batch_strides: tuple, src_a: Int32,
               src_b: Int32, dst_a: Int32, stream: cuda.CUstream):
        kernel(p_src, p_dst, len_a, len_b, tiles_a, tiles_b, batch_shape, batch_strides, src_a, src_b,
               dst_a).launch(grid=(n_blocks, 1, 1), block=(THREADS, 1, 1), stream=stream)

    one = Int32(1)
    p = make_ptr(T, 4096, cute.AddressSpace.gmem, assumed_align=size)
    return cute.compile(launch, p, p, one, one, one, one, one, (one,) * n_batch, ((one,) * n_batch,) * 2, one, one,
                        one, cuda.CUstream(0))


def piece_launcher(piece: Piece, tensors: tuple) -> Callable:
    """Compile one piece for the layouts of `tensors` and return launch(tensors) for tensors of the
    same layouts."""
    size = tensors[piece.dst.tensor].element_size()
    src_dtype = tensors[piece.src.tensor].dtype
    if piece.reduce:
        assert tensors[piece.dst.tensor].dtype == torch.float32 and src_dtype in CUTE_DTYPES
    else:
        assert tensors[piece.src.tensor].element_size() == size
    assert size in RAW, f"{size}-byte elements are not supported"
    views = [piece.src, piece.dst] + ([piece.index] if piece.index else [])
    shape, strides = merge_dims(piece.shape, [v.strides for v in views])
    if not piece.index:
        strides.append([0] * len(shape))  # the rows kernel always takes index strides
    for st in strides[:2]:  # every element's offset fits in 32 bits
        assert sum((n - 1) * abs(s) for n, s in zip(shape, st)) + abs(piece.src.offset) + abs(piece.dst.offset) < 2**31
    assert piece.bound * abs(piece.dim_stride) < 2**31

    src_unit = [d for d, n in enumerate(shape) if n > 1 and abs(strides[0][d]) == 1]
    dst_unit = [d for d, n in enumerate(shape) if n > 1 and strides[1][d] == 1]
    a = src_unit[0] if src_unit else None
    b = dst_unit[0] if dst_unit else None
    stream = lambda: cuda.CUstream(torch.cuda.current_stream().cuda_stream)
    T = RAW[size]

    def ptr(t, view, type_, align):
        return make_ptr(type_, t.data_ptr() + view.offset * t.element_size(), cute.AddressSpace.gmem,
                        assumed_align=align)

    if (piece.index is None and not piece.reduce and a is not None and b is not None and a != b
            and min(shape[a], shape[b]) >= MIN_TILE_SIDE):
        batch = [d for d in range(len(shape)) if d not in (a, b)]
        batch_shape = tuple(reversed([shape[d] for d in batch])) or (1,)
        batch_strides = tuple(tuple(reversed([st[d] for d in batch])) or (0,) for st in strides[:2])
        tiles_a, tiles_b = -(-shape[a] // TILE), -(-shape[b] // TILE)
        compiled = compile_tile(size, len(batch_shape))
        args = (shape[a], shape[b], tiles_a, tiles_b, tiles_a * tiles_b * prod(batch_shape), batch_shape,
                batch_strides, strides[0][a], strides[0][b], strides[1][a])

        def launch_tile(ts):
            src, dst = ts[piece.src.tensor], ts[piece.dst.tensor]
            compiled(ptr(src, piece.src, T, size), ptr(dst, piece.dst, T, size), *args, stream())

        return launch_tile

    r = b if b is not None else len(shape) - 1  # the row: where the dst has stride 1
    row_len = shape[r]
    row_strides = tuple(st[r] for st in strides)
    outer = [d for d in range(len(shape)) if d != r]
    outer_shape = tuple(reversed([shape[d] for d in outer])) or (1,)
    outer_strides = tuple(tuple(reversed([st[d] for d in outer])) or (0,) for st in strides)
    src_step = row_strides[0] if row_strides[0] in (0, 1, -1) else None
    dst_step = 1 if row_strides[1] == 1 else None
    idx_step = 0 if row_strides[2] == 0 else None
    vec = VECTOR_BYTES // size if dst_step == 1 and row_len > 1 and not piece.reduce else 1
    windows = -(-row_len // vec) + (1 if vec > 1 else 0)  # one more for the head before the first aligned address
    n_threads = prod(outer_shape) * windows
    assert n_threads < 2**31
    index_t = tensors[piece.index.tensor] if piece.index else None
    index_type = INDEX_TYPES[index_t.dtype] if piece.index else None
    compiled = compile_rows(size, index_type, piece.indexed, src_step, dst_step, idx_step, piece.wrap,
                            len(outer_shape), vec, piece.reduce, src_dtype if piece.reduce else None)
    T_src, T_dst = (T, T) if piece.reduce is None else (CUTE_DTYPES[src_dtype], cutlass.Float32)
    args = (row_len, windows, n_threads, outer_shape, outer_strides, row_strides, piece.bound, piece.dim_stride)

    def launch_rows(ts):
        src, dst = ts[piece.src.tensor], ts[piece.dst.tensor]
        if piece.index:
            p_idx = ptr(ts[piece.index.tensor], piece.index, index_type, ts[piece.index.tensor].element_size())
        else:  # never read
            p_idx = make_ptr(Int64, dst.data_ptr(), cute.AddressSpace.gmem, assumed_align=size)
        compiled(ptr(src, piece.src, T_src, src.element_size()), ptr(dst, piece.dst, T_dst, size), p_idx, *args,
                 stream())

    return launch_rows


def copy_builder(pieces: list, *tensors: torch.Tensor) -> Callable:
    """The kernels for `pieces` over tensors of these layouts: the call's inputs, then its output
    (meta tensors are fine). Returns fn(*inputs, out=), which runs the pieces in order."""
    layouts = [(t.shape, t.stride(), t.dtype) for t in tensors]
    launches = [piece_launcher(p, tensors) for p in pieces if prod(p.shape) > 0]

    def kernel_wrapper(*xs: torch.Tensor, out: torch.Tensor) -> torch.Tensor:
        ts = (*xs, out)
        # The kernels get these layouts and do not check them against the tensors.
        assert [(t.shape, t.stride(), t.dtype) for t in ts] == layouts
        for launch in launches:
            launch(ts)
        return out

    return kernel_wrapper
