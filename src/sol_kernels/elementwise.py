"""Elementwise apply: out = f(*inputs) per element, with torch's broadcasting.

f takes one Float32 per input and returns a Float32 (or a Boolean for a comparison), or a
tuple of them for an op with several outputs of the same shape, such as a backward that
gives the gradients of two inputs. As in
torch, each float input is first rounded to the op's common dtype, then widened to Float32,
and the result is rounded to the output dtype. A 0-dim tensor is a scalar operand and
broadcasts like any other input.

Layout. The inputs are broadcast to the output shape, and neighbouring dims that every
tensor walks as one are merged, so a contiguous 4x3x8 tensor is one run of 96. The kernel
vectorises along the dim where the output has stride 1: a "row" is one line along that dim.

Each row is cut into windows of `vec` elements whose output addresses are 16-byte aligned
(vec * the output's element size bytes, to be exact). One thread handles one window. A
window that lies wholly inside its row stores one vector; an input loads one vector when its
own address there is aligned too, and element by element otherwise, so inputs whose offset
differs from the output's do not slow the output down. The window that holds a row's first
elements before the first aligned address, and the one that holds its last elements, are
cut by the row's ends and run element by element. This peels the unaligned head and tail
inside the same kernel. An input with stride 0 along the row (a broadcast or a scalar) is
loaded once per window; one with any other stride is loaded element by element. The windows
are aligned in the first output; any other output stores one vector where its address is
aligned too, and element by element otherwise.
"""

from collections.abc import Callable
from functools import lru_cache
from math import prod

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32
from cutlass.cute.runtime import make_ptr

# float64 is left out: f computes in float32. torch.bool is stored as one byte, so it is read
# and written as Uint8. int64 is for class indices, such as cross-entropy's target.
CUTE_DTYPES = {
    torch.bfloat16: cutlass.BFloat16,
    torch.float16: cutlass.Float16,
    torch.float32: cutlass.Float32,
    torch.bool: cutlass.Uint8,
    torch.int64: cutlass.Int64,
}
THREADS = 256
VECTOR_BYTES = 16  # the widest global load and store


def merge_dims(shape, strides):
    """Drop size-1 dims and merge each pair of neighbouring dims that every tensor walks as
    one. strides holds one stride tuple per tensor. Returns the new shape and strides,
    outermost dim first."""
    dims = [(n, [s[i] for s in strides]) for i, n in enumerate(shape) if n != 1]
    merged = []
    for n, st in dims:
        if merged:
            outer_n, outer_st = merged[-1]
            if all(o == s * n for o, s in zip(outer_st, st)):
                merged[-1] = (outer_n * n, st)
                continue
        merged.append((n, st))
    if not merged:  # every dim had size 1
        merged = [(1, [0] * len(strides))]
    return [n for n, _ in merged], [[st[i] for _, st in merged] for i in range(len(strides))]


@lru_cache(maxsize=None)
def compile_kernel(f: Callable, dtypes: tuple, common_dtype: torch.dtype, row_steps: tuple,
                   n_outer: int, vec: int, n_out: int = 1):
    """The kernel for one variant: f, the tensors' dtypes (the n_out outputs' last), the common
    dtype, each tensor's stride along the row where it is static (0 or 1; None for any other
    stride; the first output's is 1), the number of outer dims (at least one) and the vector
    width. Shapes, strides and addresses are passed at run time, so one compile serves every
    case of the variant."""
    elem_types = [CUTE_DTYPES[d] for d in dtypes]
    sizes = [torch.empty(0, dtype=d).element_size() for d in dtypes]
    common = CUTE_DTYPES[common_dtype]
    n_in = len(dtypes) - n_out
    is_bool = [d == torch.bool for d in dtypes[:n_in]]

    def to_float(x, k):
        if cutlass.const_expr(is_bool[k]):
            return x.to(Float32)
        return x.to(common).to(Float32)

    def apply(xs):
        ys = f(*xs)
        return ys if isinstance(ys, tuple) else (ys,)

    @cute.kernel
    def kernel(pIn: tuple, pOut: tuple, row_len: Int32, windows: Int32, n_threads: Int32,
               outer_shape: tuple, outer_strides: tuple, row_strides: tuple):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        t = bidx * THREADS + tidx
        if t < n_threads:
            # the start of this thread's row in every tensor
            row = t // windows
            starts = []
            for k, p in enumerate(list(pIn) + list(pOut)):
                starts.append(p + cute.make_layout(outer_shape, stride=outer_strides[k])(row))
            # each tensor's stride along the row, static where it is 0 or 1
            steps = [row_strides[k] if row_steps[k] is None else row_steps[k] for k in range(n_in + n_out)]
            pos = (t % windows) * vec
            if cutlass.const_expr(vec > 1):
                # shift the windows so the first output's are aligned; the first may start before the row
                pos -= (starts[n_in].toint() // sizes[n_in]) % vec

            if (pos >= 0) & (pos + vec <= row_len):
                rIn = []
                for k in cutlass.range_constexpr(n_in):
                    r = cute.make_rmem_tensor(cute.make_layout(vec), elem_types[k])
                    src = starts[k] + pos * steps[k]
                    layout = cute.make_layout(vec, stride=steps[k])
                    if cutlass.const_expr(row_steps[k] == 1 and vec > 1) and src.toint() % (vec * sizes[k]) == 0:
                        cute.autovec_copy(cute.make_tensor(src.align(vec * sizes[k]), layout), r)
                    else:
                        cute.autovec_copy(cute.make_tensor(src, layout), r)
                    rIn.append(r)
                rOut = [cute.make_rmem_tensor(cute.make_layout(vec), elem_types[n_in + j]) for j in range(n_out)]
                for i in cutlass.range_constexpr(vec):
                    ys = apply([to_float(r[i], k) for k, r in enumerate(rIn)])
                    for j in cutlass.range_constexpr(n_out):
                        rOut[j][i] = ys[j].to(elem_types[n_in + j])
                for j in cutlass.range_constexpr(n_out):
                    k = n_in + j
                    dst = starts[k] + pos * steps[k]
                    if cutlass.const_expr(j == 0):
                        cute.autovec_copy(rOut[j], cute.make_tensor(dst.align(vec * sizes[k]), cute.make_layout(vec)))
                    elif cutlass.const_expr(row_steps[k] == 1 and vec > 1) and dst.toint() % (vec * sizes[k]) == 0:
                        cute.autovec_copy(rOut[j], cute.make_tensor(dst.align(vec * sizes[k]), cute.make_layout(vec)))
                    else:
                        cute.autovec_copy(rOut[j], cute.make_tensor(dst, cute.make_layout(vec, stride=steps[k])))
            else:
                for i in cutlass.range_constexpr(vec):
                    if (pos + i >= 0) & (pos + i < row_len):
                        xs = []
                        for k in cutlass.range_constexpr(n_in):
                            g = cute.make_tensor(starts[k] + (pos + i) * steps[k], cute.make_layout(1))
                            xs.append(to_float(g[0], k))
                        ys = apply(xs)
                        for j in cutlass.range_constexpr(n_out):
                            k = n_in + j
                            out = cute.make_tensor(starts[k] + (pos + i) * steps[k], cute.make_layout(1))
                            out[0] = ys[j].to(elem_types[k])

    @cute.jit
    def launcher(pIn: tuple, pOut: tuple, row_len: Int32, windows: Int32, n_threads: Int32,
                 outer_shape: tuple, outer_strides: tuple, row_strides: tuple, stream: cuda.CUstream):
        blocks = (n_threads + THREADS - 1) // THREADS
        kernel(pIn, pOut, row_len, windows, n_threads, outer_shape, outer_strides, row_strides).launch(
            grid=(blocks, 1, 1), block=(THREADS, 1, 1), stream=stream)

    # any address will do: the kernel is not specialized on alignment
    p = [make_ptr(e, 4096, cute.AddressSpace.gmem, assumed_align=s) for e, s in zip(elem_types, sizes)]
    one = Int32(1)
    return cute.compile(launcher, tuple(p[:n_in]), tuple(p[n_in:]), one, one, one, (one,) * n_outer,
                        ((one,) * n_outer,) * len(dtypes), (one,) * len(dtypes), cuda.CUstream(0))


def elementwise_builder(f: Callable, *inputs: torch.Tensor, out_like, common_dtype: torch.dtype) -> Callable:
    """The kernel for the inputs' and the outputs' shapes, strides and dtypes. out_like (meta
    tensors are fine) gives the output's shape, strides and dtype, or a tuple of them, one per
    output of f, all of the same shape; common_dtype is the dtype torch rounds the float inputs
    to before computing. Returns fn(*inputs, out=), with out a tensor or a tuple like out_like."""
    outs_like = out_like if isinstance(out_like, tuple) else (out_like,)
    for x in inputs:
        assert x.dtype in CUTE_DTYPES, f"{x.dtype} is not supported"
    assert all(o.dtype in CUTE_DTYPES for o in outs_like) and common_dtype in CUTE_DTYPES
    out_shape = outs_like[0].shape
    assert all(o.shape == out_shape for o in outs_like)
    assert torch.broadcast_shapes(*(x.shape for x in inputs)) == out_shape
    assert 0 < outs_like[0].numel() < 2**31  # the kernel indexes with 32-bit integers

    views = [x.broadcast_to(out_shape) for x in inputs]
    in_strides = [v.stride() for v in views]
    out_strides = [o.stride() for o in outs_like]
    shape, strides = merge_dims(out_shape, in_strides + out_strides)
    for st in strides:  # the furthest element of every tensor is within 32-bit offsets
        assert sum((n - 1) * abs(s) for n, s in zip(shape, st)) < 2**31

    # the row dim: where the first output has stride 1. A dense output has one, unless it
    # holds a single element.
    first = len(inputs)
    row_dim = strides[first].index(1) if 1 in strides[first] else len(shape) - 1
    row_len = shape[row_dim]
    row_strides = [st[row_dim] for st in strides]
    outer_shape = tuple(reversed([n for i, n in enumerate(shape) if i != row_dim]))
    outer_strides = tuple(tuple(reversed([s for i, s in enumerate(st) if i != row_dim])) for st in strides)
    if not outer_shape:  # one row; the kernel still takes one outer dim
        outer_shape, outer_strides = (1,), ((0,),) * len(strides)
    rows = prod(outer_shape)

    dtypes = tuple(x.dtype for x in inputs) + tuple(o.dtype for o in outs_like)
    sizes = [torch.empty(0, dtype=d).element_size() for d in dtypes]
    unit_sizes = [size for size, s in zip(sizes, row_strides) if s == 1]  # includes the first output
    vec = VECTOR_BYTES // max(unit_sizes) if row_len > 1 else 1
    assert vec == 1 or row_strides[first] == 1
    windows = -(-row_len // vec) + (1 if vec > 1 else 0)  # one more for the peeled head
    assert rows * windows < 2**31  # one thread per window
    row_steps = tuple(s if s in (0, 1) else None for s in row_strides)
    compiled = compile_kernel(f, dtypes, common_dtype, row_steps, len(outer_shape), vec, len(outs_like))

    elem_types = [CUTE_DTYPES[d] for d in dtypes]

    def kernel_wrapper(*xs: torch.Tensor, out):
        # The kernel gets these layouts and does not check them against the tensors.
        outs = out if isinstance(out, tuple) else (out,)
        views = [x.broadcast_to(out_shape) for x in xs]
        assert [v.stride() for v in views] == in_strides
        assert [(o.shape, o.stride()) for o in outs] == [(out_shape, s) for s in out_strides]
        assert tuple(x.dtype for x in xs) + tuple(o.dtype for o in outs) == dtypes
        # only element alignment is promised; the kernel checks the rest at run time
        p = [make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=s)
             for t, e, s in zip(views + list(outs), elem_types, sizes)]
        compiled(tuple(p[:first]), tuple(p[first:]), row_len, windows, rows * windows, outer_shape, outer_strides,
                 tuple(row_strides), cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return kernel_wrapper
