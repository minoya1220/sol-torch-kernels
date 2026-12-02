"""Rotary position embedding of q and k in one launch.

q is (B, T, Hq, D) and k is (B, T, Hk, D), each with stride 1 along D and any other strides,
such as views of one fused qkv projection. cos and sin are float32 tables of (S, D/2): the
angle of pair i at position p is at [p, i]. Token t of either sits at position t + offset.
Pair i is (x[i], x[i + D/2]) in the half-split layout (rotate_half, as in Llama) and
(x[2i], x[2i + 1]) in the interleaved one (as in GPT-J). Each pair is rotated in float32:

    y1 = x1 cos - x2 sin,   y2 = x2 cos + x1 sin

The backward rotates the output's gradient by the opposite angle, so it is the same kernel
with sin negated. The outputs are contiguous.

One thread rotates `vec` pairs of one (b, t, h) row: one vector load from each half (or one
of 2 vec elements, interleaved) and one of each table. A load whose address is not aligned
to its width runs element by element.
"""

from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32
from cutlass.cute.runtime import make_ptr

from sol_kernels.elementwise import CUTE_DTYPES, VECTOR_BYTES

THREADS = 256


@lru_cache(maxsize=None)
def compile_rope(dtype: torch.dtype, vec: int, interleaved: bool, backward: bool):
    t = CUTE_DTYPES[dtype]
    size = torch.empty(0, dtype=dtype).element_size()
    width = 2 * vec if interleaved else vec  # elements of x one load reads

    @cute.jit
    def load(p, n: cutlass.Constexpr, dtype, nbytes: cutlass.Constexpr):
        r = cute.make_rmem_tensor(cute.make_layout(n), dtype)
        if p.toint() % (n * nbytes) == 0:
            cute.autovec_copy(cute.make_tensor(p.align(n * nbytes), cute.make_layout(n)), r)
        else:
            cute.autovec_copy(cute.make_tensor(p, cute.make_layout(n)), r)
        return r

    @cute.jit
    def store(r, p, n: cutlass.Constexpr):
        if p.toint() % (n * size) == 0:
            cute.autovec_copy(r, cute.make_tensor(p.align(n * size), cute.make_layout(n)))
        else:
            cute.autovec_copy(r, cute.make_tensor(p, cute.make_layout(n)))

    @cute.jit
    def rotate_row(src, dst, shape: tuple, in_strides: tuple, out_strides: tuple, row, j, p_cos, p_sin, half, offset):
        """Rotate pairs j to j + vec - 1 of one row; shape is (H, T, B), the row index counts h fastest."""
        pos = (row // shape[0]) % shape[1] + offset
        src = src + cute.make_layout(shape, stride=in_strides)(row)
        dst = dst + cute.make_layout(shape, stride=out_strides)(row)
        c = load(p_cos + pos * half + j, vec, Float32, 4)
        s = load(p_sin + pos * half + j, vec, Float32, 4)
        if cutlass.const_expr(backward):
            for i in cutlass.range_constexpr(vec):
                s[i] = -s[i]
        if cutlass.const_expr(interleaved):
            x = load(src + 2 * j, width, t, size)
            y = cute.make_rmem_tensor(cute.make_layout(width), t)
            for i in cutlass.range_constexpr(vec):
                x1, x2 = x[2 * i].to(Float32), x[2 * i + 1].to(Float32)
                y[2 * i] = (x1 * c[i] - x2 * s[i]).to(t)
                y[2 * i + 1] = (x2 * c[i] + x1 * s[i]).to(t)
            store(y, dst + 2 * j, width)
        else:
            a = load(src + j, vec, t, size)
            b = load(src + half + j, vec, t, size)
            ya = cute.make_rmem_tensor(cute.make_layout(vec), t)
            yb = cute.make_rmem_tensor(cute.make_layout(vec), t)
            for i in cutlass.range_constexpr(vec):
                x1, x2 = a[i].to(Float32), b[i].to(Float32)
                ya[i] = (x1 * c[i] - x2 * s[i]).to(t)
                yb[i] = (x2 * c[i] + x1 * s[i]).to(t)
            store(ya, dst + j, vec)
            store(yb, dst + half + j, vec)

    @cute.kernel
    def kernel(p_in: tuple, p_out: tuple, p_cos: cute.Pointer, p_sin: cute.Pointer, shapes: tuple, in_strides: tuple,
               out_strides: tuple, q_rows: Int32, windows: Int32, n_threads: Int32, half: Int32, offset: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        th = bidx * THREADS + tidx
        if th < n_threads:
            row, j = th // windows, (th % windows) * vec
            if row < q_rows:
                rotate_row(p_in[0], p_out[0], shapes[0], in_strides[0], out_strides[0], row, j, p_cos, p_sin, half, offset)
            else:
                rotate_row(p_in[1], p_out[1], shapes[1], in_strides[1], out_strides[1], row - q_rows, j, p_cos, p_sin,
                           half, offset)

    @cute.jit
    def launcher(p_in: tuple, p_out: tuple, p_cos: cute.Pointer, p_sin: cute.Pointer, shapes: tuple, in_strides: tuple,
                 out_strides: tuple, q_rows: Int32, windows: Int32, n_threads: Int32, half: Int32, offset: Int32,
                 stream: cuda.CUstream):
        kernel(p_in, p_out, p_cos, p_sin, shapes, in_strides, out_strides, q_rows, windows, n_threads, half,
               offset).launch(grid=((n_threads + THREADS - 1) // THREADS, 1, 1), block=(THREADS, 1, 1), stream=stream)

    p = make_ptr(t, 4096, cute.AddressSpace.gmem, assumed_align=size)
    pf = make_ptr(Float32, 4096, cute.AddressSpace.gmem, assumed_align=4)
    one = Int32(1)
    dims = ((one,) * 3,) * 2
    return cute.compile(launcher, (p, p), (p, p), pf, pf, dims, dims, dims, one, one, one, one, one,
                        cuda.CUstream(0))


def row_layout(x):
    """x's (H, T, B) shape and strides: the row index counts heads fastest."""
    return tuple(reversed(x.shape[:3])), tuple(reversed(x.stride()[:3]))


def rope_builder(q: torch.Tensor, k: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor, *, offset: int,
                 interleaved: bool, backward: bool = False):
    """Returns fn(q, k, cos, sin, out=(q_out, k_out)) for these layouts."""
    b, n_t, hq, d = q.shape
    assert k.dim() == 4 and k.shape[:2] == (b, n_t) and k.shape[3] == d and d % 2 == 0
    assert q.dtype == k.dtype and q.stride(3) == 1 and k.stride(3) == 1
    half = d // 2
    assert cos.dtype == sin.dtype == torch.float32 and cos.is_contiguous() and sin.is_contiguous()
    assert cos.shape == sin.shape and cos.shape[1] == half and 0 <= offset and offset + n_t <= cos.shape[0]
    for x in (q, k, cos):
        assert sum((n - 1) * s for n, s in zip(x.shape, x.stride())) < 2**31  # 32-bit offsets
    size = q.element_size()
    vec = VECTOR_BYTES // size // (2 if interleaved else 1)
    while half % vec:
        vec //= 2
    compiled = compile_rope(q.dtype, vec, interleaved, backward)
    shapes, in_strides = zip(row_layout(q), row_layout(k))
    out_strides = tuple(tuple(reversed(torch.empty(x.shape, device="meta").stride()[:3])) for x in (q, k))
    q_rows = b * n_t * hq
    windows = half // vec
    n_threads = (q_rows + b * n_t * k.shape[2]) * windows
    assert n_threads < 2**31
    e = CUTE_DTYPES[q.dtype]
    built = [(x.shape, x.dtype) for x in (q, k, cos, sin)]

    def ptr(x, dtype):
        return make_ptr(dtype, x.data_ptr(), cute.AddressSpace.gmem, assumed_align=x.element_size())

    def fn(q, k, cos, sin, *, out):
        # the kernel gets these layouts and does not check them against the tensors
        assert [(x.shape, x.dtype) for x in (q, k, cos, sin)] == built and (row_layout(q)[1], row_layout(k)[1]) == in_strides
        assert [(o.shape, o.dtype) for o in out] == built[:2] and all(o.is_contiguous() for o in out)
        compiled((ptr(q, e), ptr(k, e)), (ptr(out[0], e), ptr(out[1], e)), ptr(cos, Float32), ptr(sin, Float32),
                 shapes, in_strides, out_strides, q_rows, windows, n_threads, half, offset,
                 cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return fn
