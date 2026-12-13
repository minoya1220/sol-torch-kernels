"""layer_norm and rms_norm backward over the last dim, from the statistics the forward saved:
mean and rstd for layer_norm, rstd for rms_norm. With g = dy w and xhat = (x - mean) rstd
(x rstd for rms_norm),
    dx = rstd (g - mean(g) - xhat mean(g xhat)),  dw = sum over rows of dy xhat,  db = sum of dy,
and rms_norm drops the mean and its term.

dx needs each row's two means; dw and db sum down the columns. Done as two kernels, the second
would read dy and x again, and with them 10 bytes per bf16 element move where 6 must. So for
rows that fit, one kernel does both: a team of threads takes a row, holds it in registers, sums
the row's means across the team, writes dx and adds dy xhat and dy into per-thread column sums,
then moves to its next row. Each thread keeps the same columns from row to row, so its column
sums stay in registers until the end, when each team writes them as one row of a float32
workspace. A small reduction sums the workspace's rows into dw and db.

A row fits when each thread holds at most WINDOWS windows of 16 bytes with at most MAX_TEAM
threads to a row: 8192 bf16 or 4096 float32 elements. Longer rows take two kernels on the
reduction builder: dx as a fused row op, then dw and db as a sum down the rows.
"""

from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32
from cutlass.cute.runtime import make_ptr

from sol_kernels.elementwise import CUTE_DTYPES, VECTOR_BYTES
from sol_kernels.reduction import pow2_ceil, reduction_builder
from sol_kernels.reduction_ops import ReductionOp, first

WINDOWS = 2      # windows a thread holds of each row
MAX_TEAM = 512   # threads to a row; at 1024 the registers would not fit
BLOCK = 256      # threads per block when a team is a warp or less
CPU_SMS = 36     # the RTX 5060 Ti's, so that a compile without a GPU sizes the grid as that card would


# the column sums of the workspace: dw and db, or dw alone
SUMS = {2: ReductionOp("column_sums", (Float32, Float32), lambda: (Float32(0.0),) * 2,
                       lambda s, xs, i: (s[0] + xs[0], s[1] + xs[1]), lambda a, b: (a[0] + b[0], a[1] + b[1]),
                       lambda s, n, p: s, None, reduce_inputs=2),
        1: ReductionOp("column_sum", (Float32,), lambda: (Float32(0.0),), lambda s, xs, i: (s[0] + xs[0],),
                       lambda a, b: (a[0] + b[0],), first, None)}


@lru_cache(maxsize=None)
def compile_kernel(dtypes: tuple, centered: bool, vec: int, team: int):
    """dtypes: dy, x, w, dx, then the saved statistics (mean and rstd, or rstd). centered: layer_norm's
    mean and db. team: threads to a row."""
    types = [CUTE_DTYPES[d] for d in dtypes]
    sizes = [torch.empty(0, dtype=d).element_size() for d in dtypes]
    dy_t, x_t, w_t, dx_t = types[:4]
    block = max(team, BLOCK)
    n_sums = 2 if centered else 1  # the row sums, and also the column sums
    width = WINDOWS * vec

    @cute.jit
    def load(p, pos, n, k):
        """The window of vec elements at pos of a row of tensor k, which starts at p; 0 past n."""
        r = cute.make_rmem_tensor(cute.make_layout(vec), types[k])
        if pos + vec <= n:
            src = p + pos
            if cutlass.const_expr(vec > 1) and src.toint() % (vec * sizes[k]) == 0:
                cute.autovec_copy(cute.make_tensor(src.align(vec * sizes[k]), cute.make_layout(vec)), r)
            else:
                cute.autovec_copy(cute.make_tensor(src, cute.make_layout(vec)), r)
        else:
            r.fill(0.0)
            for i in cutlass.range_constexpr(vec):
                if pos + i < n:
                    r[i] = cute.make_tensor(p + pos + i, cute.make_layout(1))[0]
        return r

    @cute.jit
    def store(r, p, pos, n, size: cutlass.Constexpr):
        """Store the window r at pos of a row that starts at p, up to n."""
        if pos + vec <= n:
            dst = p + pos
            if cutlass.const_expr(vec > 1) and dst.toint() % (vec * size) == 0:
                cute.autovec_copy(r, cute.make_tensor(dst.align(vec * size), cute.make_layout(vec)))
            else:
                cute.autovec_copy(r, cute.make_tensor(dst, cute.make_layout(vec)))
        else:
            for i in cutlass.range_constexpr(vec):
                if pos + i < n:
                    cute.make_tensor(p + pos + i, cute.make_layout(1))[0] = r[i]

    @cute.jit
    def team_sum(sums, tidx, buffers):
        """Sum sums[k] over the team's threads; every thread gets the totals."""
        for b in cutlass.range_constexpr(min(team, 32).bit_length() - 1):
            for k in cutlass.range_constexpr(n_sums):
                sums[k] = sums[k] + cute.arch.shuffle_sync_bfly(sums[k], 1 << b)
        if cutlass.const_expr(team > 32):  # across the team's warps through shared memory
            warps = team // 32
            if tidx % 32 == 0:
                for k in cutlass.range_constexpr(n_sums):
                    buffers[k][tidx // 32] = sums[k]
            cute.arch.sync_threads()
            # teams of 64 and 128 threads share a block of 256, each with its own warps' slots
            for k in cutlass.range_constexpr(n_sums):
                sums[k] = buffers[k][(tidx // team) * warps + tidx % warps]
            cute.arch.sync_threads()  # before the next row writes the buffers again
            for b in cutlass.range_constexpr(warps.bit_length() - 1):
                for k in cutlass.range_constexpr(n_sums):
                    sums[k] = sums[k] + cute.arch.shuffle_sync_bfly(sums[k], 1 << b)

    @cute.kernel
    def kernel(p_dy: cute.Pointer, p_x: cute.Pointer, p_w: cute.Pointer, p_dx: cute.Pointer, p_stats: tuple,
               p_work: tuple, rows: Int32, cols: Int32, row_strides: tuple, steps: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        grid, _, _ = cute.arch.grid_dim()
        lane = tidx % team
        t = bidx * (block // team) + tidx // team  # this team's row of the workspace
        n_teams = grid * (block // team)
        smem = cutlass.memory.SmemAllocator()
        buffers = None
        if cutlass.const_expr(team > 32):
            buffers = [smem.allocate_tensor(Float32, cute.make_layout(block // 32), byte_alignment=16)
                       for _ in range(n_sums)]

        w = cute.make_rmem_tensor(cute.make_layout(width), Float32)
        col_sums = [cute.make_rmem_tensor(cute.make_layout(width), Float32) for _ in range(n_sums)]
        for j in cutlass.range_constexpr(WINDOWS):
            r = load(p_w, (lane + j * team) * vec, cols, 2)
            for i in cutlass.range_constexpr(vec):
                w[j * vec + i] = r[i].to(Float32)
        for k in cutlass.range_constexpr(n_sums):
            col_sums[k].fill(0.0)
        dy = cute.make_rmem_tensor(cute.make_layout(width), dy_t)
        x = cute.make_rmem_tensor(cute.make_layout(width), x_t)
        stats = cute.make_rmem_tensor(cute.make_layout(2), Float32)  # mean (0 for rms_norm) and rstd
        sums = cute.make_rmem_tensor(cute.make_layout(n_sums), Float32)

        # every team takes the same number of steps, so that the whole warp and block reach each
        # shuffle and barrier; a team past the last row loads and stores nothing
        for s in range(steps):
            row = t + s * n_teams
            sums.fill(0.0)
            stats.fill(0.0)
            if row < rows:
                for k in cutlass.range_constexpr(len(p_stats)):
                    stats[2 - len(p_stats) + k] = cute.make_tensor(p_stats[k] + row, cute.make_layout(1))[0].to(Float32)
                for j in cutlass.range_constexpr(WINDOWS):
                    pos = (lane + j * team) * vec
                    r_dy = load(p_dy + row * row_strides[0], pos, cols, 0)
                    r_x = load(p_x + row * row_strides[1], pos, cols, 1)
                    for i in cutlass.range_constexpr(vec):
                        dy[j * vec + i] = r_dy[i]
                        x[j * vec + i] = r_x[i]
                        if pos + i < cols:
                            g = r_dy[i].to(Float32) * w[j * vec + i]
                            if cutlass.const_expr(centered):
                                sums[0] = sums[0] + g
                            sums[n_sums - 1] = sums[n_sums - 1] + g * (r_x[i].to(Float32) - stats[0]) * stats[1]
            team_sum(sums, tidx, buffers)
            if row < rows:
                inv_cols = Float32(1.0) / cols.to(Float32)
                mean_g, mean_gx = sums[0] * inv_cols, sums[n_sums - 1] * inv_cols  # mean_g unused for rms_norm
                for j in cutlass.range_constexpr(WINDOWS):
                    pos = (lane + j * team) * vec
                    out = cute.make_rmem_tensor(cute.make_layout(vec), dx_t)
                    for i in cutlass.range_constexpr(vec):
                        e = j * vec + i
                        d, xhat = dy[e].to(Float32), (x[e].to(Float32) - stats[0]) * stats[1]
                        if cutlass.const_expr(centered):
                            out[i] = (stats[1] * (d * w[e] - mean_g - xhat * mean_gx)).to(dx_t)
                            col_sums[1][e] = col_sums[1][e] + d
                        else:
                            out[i] = (stats[1] * (d * w[e] - xhat * mean_gx)).to(dx_t)
                        col_sums[0][e] = col_sums[0][e] + d * xhat
                    store(out, p_dx + row * row_strides[2], pos, cols, sizes[3])

        for j in cutlass.range_constexpr(WINDOWS):
            pos = (lane + j * team) * vec
            for k in cutlass.range_constexpr(n_sums):
                out = cute.make_rmem_tensor(cute.make_layout(vec), Float32)
                for i in cutlass.range_constexpr(vec):
                    out[i] = col_sums[k][j * vec + i]
                store(out, p_work[k] + t * cols, pos, cols, 4)

    @cute.jit
    def launch(p_dy: cute.Pointer, p_x: cute.Pointer, p_w: cute.Pointer, p_dx: cute.Pointer, p_stats: tuple,
               p_work: tuple, rows: Int32, cols: Int32, row_strides: tuple, steps: Int32, grid: Int32,
               stream: cuda.CUstream):
        kernel(p_dy, p_x, p_w, p_dx, p_stats, p_work, rows, cols, row_strides, steps).launch(
            grid=(grid, 1, 1), block=(block, 1, 1), stream=stream)

    # placeholders to compile with: the kernel is not specialized on alignment
    p = [make_ptr(t, 4096, cute.AddressSpace.gmem, assumed_align=s) for t, s in zip(types, sizes)]
    p_work = tuple(make_ptr(Float32, 4096, cute.AddressSpace.gmem, assumed_align=4) for _ in range(n_sums))
    one = Int32(1)
    return cute.compile(launch, *p[:4], tuple(p[4:]), p_work, one, one, (one,) * 3, one, one, cuda.CUstream(0))


def fused_builder(dy, x, w, *stats):
    """dx, dw and (with mean and rstd) db in one pass, for rows of at most 8192 bf16 or 4096
    float32 elements. Returns fn(dy, x, w, *stats, out=(dx, dw[, db])), or None when the rows
    are longer."""
    cols = x.shape[-1]
    dtypes = tuple(t.dtype for t in (dy, x, w)) + (x.dtype,) + tuple(t.dtype for t in stats)
    vec = VECTOR_BYTES // max(torch.empty(0, dtype=d).element_size() for d in dtypes[:4])
    windows = -(-cols // vec)
    team = pow2_ceil(-(-windows // WINDOWS))
    if team > MAX_TEAM:
        return None
    rows = x.numel() // cols
    block = max(team, BLOCK)
    sms = torch.cuda.get_device_properties(x.device).multi_processor_count if x.is_cuda else CPU_SMS
    # 512 threads on each SM, which their registers leave room for: every block runs at once,
    # since a block that waited for another to finish would run all its rows after the rest
    grid = max(1, min(sms * max(1, 512 // block), -(-rows // (block // team))))
    n_teams = grid * (block // team)
    steps = -(-rows // n_teams)
    # one workspace per column sum: dw and db for layer_norm (mean and rstd), dw for rms_norm
    work = [torch.empty(n_teams, cols, dtype=torch.float32, device=x.device) for _ in stats]
    sums = reduction_builder(SUMS[len(work)], *work, dims=(0,), outs_like=(torch.empty_like(w, device="meta"),) * len(work))
    compiled = compile_kernel(dtypes, len(stats) == 2, vec, team)

    def rows_of(t):  # a 2-D view with stride 1 along the row; dy, x and dx are dense along their rows
        return t.view(-1, cols)

    shapes = [rows_of(t).stride() for t in (dy, x)]
    assert x.numel() < 2**31 and all(st[1] == 1 for st in shapes)

    def kernel_wrapper(dy, x, w, *stats, out):
        dx, params = out[0], out[1:]
        views = [rows_of(t) for t in (dy, x, dx)]
        assert [v.stride() for v in views[:2]] == shapes and views[2].stride()[1] == 1
        assert w.is_contiguous() and all(s.is_contiguous() for s in stats)
        if rows == 0:
            return out
        tensors = (dy, x, w, dx) + stats
        p = [make_ptr(CUTE_DTYPES[t.dtype], t.data_ptr(), cute.AddressSpace.gmem, assumed_align=t.element_size())
             for t in tensors]
        p_work = tuple(make_ptr(Float32, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=4) for t in work)
        compiled(*p[:4], tuple(p[4:]), p_work, rows, cols, tuple(v.stride(0) for v in views), steps, grid,
                 cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        sums(*work, out=tuple(params))
        return out

    return kernel_wrapper


# The two-kernel path for longer rows: dx as a fused op over each row, then dw and db over the rows.
def layer_norm_bwd_update(s, xs, i):
    dy, x, w, mean, rstd = xs
    g = dy * w
    return s[0] + g, s[1] + g * (x - mean) * rstd


LAYER_NORM_BWD = ReductionOp("layer_norm_bwd", (Float32, Float32), lambda: (Float32(0.0),) * 2, layer_norm_bwd_update,
                             lambda a, b: (a[0] + b[0], a[1] + b[1]),
                             lambda s, n, p: (s[0] * (1.0 / n), s[1] * (1.0 / n)), None, reduce_inputs=5,
                             epilogue=lambda xs, v, p: xs[4] * (xs[0] * xs[2] - v[0] - (xs[1] - xs[3]) * xs[4] * v[1]))
LAYER_NORM_BWD_PARAMS = ReductionOp("layer_norm_bwd_params", (Float32, Float32), lambda: (Float32(0.0),) * 2,
                                    lambda s, xs, i: (s[0] + xs[0] * (xs[1] - xs[2]) * xs[3], s[1] + xs[0]),
                                    lambda a, b: (a[0] + b[0], a[1] + b[1]), lambda s, n, p: s, None, reduce_inputs=4)
RMS_NORM_BWD = ReductionOp("rms_norm_bwd", (Float32,), lambda: (Float32(0.0),),
                           lambda s, xs, i: (s[0] + xs[0] * xs[2] * xs[1] * xs[3],), lambda a, b: (a[0] + b[0],),
                           lambda s, n, p: (s[0] * (1.0 / n),), None, reduce_inputs=4,
                           epilogue=lambda xs, v, p: xs[3] * (xs[0] * xs[2] - xs[1] * xs[3] * v[0]))
RMS_NORM_BWD_PARAMS = ReductionOp("rms_norm_bwd_params", (Float32,), lambda: (Float32(0.0),),
                                  lambda s, xs, i: (s[0] + xs[0] * xs[1] * xs[2],), lambda a, b: (a[0] + b[0],),
                                  first, None, reduce_inputs=3)


def two_pass_builder(dx_op, params_op, dy, x, w, *stats):
    dx_fn = reduction_builder(dx_op, dy, x, w, *stats, dims=(x.dim() - 1,), outs_like=(torch.empty_like(x, device="meta"),))
    params_fn = reduction_builder(params_op, dy, x, *stats, dims=tuple(range(x.dim() - 1)),
                                  outs_like=(torch.empty_like(w, device="meta"),) * len(params_op.state))

    def kernel_wrapper(dy, x, w, *stats, out):
        dx_fn(dy, x, w, *stats, out=out[:1])
        params_fn(dy, x, *stats, out=out[1:])
        return out

    return kernel_wrapper


def layer_norm_bwd_builder(dy, x, w, b, mean, rstd):
    """layer_norm's backward over the last dim, in the order of torch's
    native_layer_norm_backward. b only gives db its shape. Returns
    fn(dy, x, w, b, mean, rstd, out=(dx, dw, db))."""
    fn = (fused_builder(dy, x, w, mean, rstd)
          or two_pass_builder(LAYER_NORM_BWD, LAYER_NORM_BWD_PARAMS, dy, x, w, mean, rstd))
    return lambda dy, x, w, b, mean, rstd, out: fn(dy, x, w, mean, rstd, out=out)


def rms_norm_bwd_builder(dy, x, w, rstd):
    """rms_norm's backward over the last dim. Returns fn(dy, x, w, rstd, out=(dx, dw))."""
    return fused_builder(dy, x, w, rstd) or two_pass_builder(RMS_NORM_BWD, RMS_NORM_BWD_PARAMS, dy, x, w, rstd)
