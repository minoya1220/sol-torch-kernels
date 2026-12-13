"""Scan: an inclusive scan along one dim of a tensor, or along all of it in row-major order,
with an op's update and combine.

An op (sol_kernels/scan_ops.py) keeps a state, a tuple of Float32 or Int32 parts, as a reduction
does. update(state, xs, i) folds in the element at position i of its line, combine(a, b) merges
the state of a stretch with the state of the stretch right after it, and finish turns the state
at an element into the values stored there. combine must be associative but need not be
commutative: cummax's ties go to the later index. Each element is widened to Float32 before
update, so sums accumulate in float32. The state at element i covers elements 0 to i of its line.

Layout. The input's dims split into the scanned dims (the line) and the rest (kept dims, one
line each). The line's dims keep their order, since the position along it is row-major, and
neighbouring dims that every tensor walks as one are merged, so a contiguous tensor scanned as a
whole has one line dim. The kept dims are sorted by the first input's stride and merged. Merged
dims are passed innermost first. Then one of two modes:

- inner, when the first input has stride 1 along the line: a team of TX lanes (a power of two)
  scans one line in tiles. A tile gives each lane `per` neighbouring windows of `vec` elements,
  aligned in the first input as in the reduction builder. Each lane folds its windows into one
  state; the team scans those states with warp shuffles, and through shared memory across warps,
  so each lane learns the state of everything before its windows; the lane then folds its
  elements again from that state and stores each result. A carry holds the state of the tiles
  before.
- outer, when the first input has stride 1 along the innermost kept dim instead: each thread
  takes a window of `vec` neighbouring lines and walks along them, with one vector load per step.

If the first input has stride 1 along neither, the mode whose fast axis has the smaller stride
runs with vec = 1.

Split. When one team (inner) or thread (outer) per line would leave the card idle, each line is
cut into chunks along grid y. A first kernel folds each chunk into a state in a workspace; a
second folds the states of the chunks before its own into its carry and scans its chunk. A split
line is read twice.

Compact (masked_select), the one exclusive scan: the op counts the mask, input 1, and where it is
set, the element of input 0 is stored at the output position given by the count before it. The
output is 1-D. No torch op takes a plain exclusive scan, so there is no flag for one.

An op may give a narrow variant without its error terms (cumprod, logcumsumexp), which runs
when no output is float32.

Shapes, strides and addresses are run-time arguments, so one compile serves every case with the
same op, dtypes, mode, team shape, vector width, number of merged dims and split flag.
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

from sol_kernels.elementwise import VECTOR_BYTES, merge_dims
from sol_kernels.reduction import BLOCK, CPU_SMS, STATE_DTYPES, dim_size, element_type, pow2_ceil

MAX_CHUNKS = 256
PER = 4  # windows per lane per tile, in the inner mode, for lines long enough


def choose(cond, a: tuple, b: tuple) -> tuple:
    """a where cond holds, else b, part by part."""
    return tuple(type(x)(cutlass.select_(cond, x, y)) for x, y in zip(a, b))


@lru_cache(maxsize=None)
def compile_kernels(op, in_dtypes: tuple, out_dtypes: tuple, mode: str, vec: int, tx: int, per: int, steps: tuple,
                    n_kept: int, n_line: int, split: bool):
    """The kernels for one variant. steps holds each tensor's stride along the vector axis
    where it is static (0 or 1; None for any other stride), inputs first, then outputs."""
    dtypes = in_dtypes + out_dtypes
    types = [element_type(d) for d in dtypes]
    sizes = [torch.empty(0, dtype=d).element_size() for d in dtypes]
    n_in, n_out, n_parts = len(in_dtypes), len(out_dtypes), len(op.state)
    n_all = n_in + n_out

    def load(x, k):
        """An element of input k as the Float32 that update takes; a bool is 0 or 1."""
        if cutlass.const_expr(dtypes[k] == torch.bool):
            return cutlass.select_(x != 0, Float32(1.0), Float32(0.0))
        return x.to(Float32)

    def in_line(p, length):
        return (p >= 0) & (p < length)

    def align_shift(p, k):
        """How many elements of tensor k p lies past a vec-aligned address."""
        return Int32((p.toint() // sizes[k]) % vec)

    def get(regs, j):
        return tuple(r[j] for r in regs)

    @cute.jit
    def put(regs, j, state):
        for k in cutlass.range_constexpr(n_parts):
            regs[k][j] = state[k]

    @cute.jit
    def load_window(at, pos, length, step, live):
        """Registers holding the window of vec elements at pos of each input, and whether the
        window lies wholly inside [0, length). Elements outside, or all if not live, stay unset."""
        inside = live & (pos >= 0) & (pos + vec <= length)
        regs = []
        for k in cutlass.range_constexpr(n_in):
            r = cute.make_rmem_tensor(cute.make_layout(vec), types[k])
            src = at[k] + pos * step[k]
            if inside:
                aligned = vec * sizes[k]
                if cutlass.const_expr(steps[k] == 1 and vec > 1) and src.toint() % aligned == 0:
                    cute.autovec_copy(cute.make_tensor(src.align(aligned), cute.make_layout(vec)), r)
                else:
                    cute.autovec_copy(cute.make_tensor(src, cute.make_layout(vec, stride=step[k])), r)
            elif live:
                for i in cutlass.range_constexpr(vec):
                    if in_line(pos + i, length):
                        r[i] = cute.make_tensor(at[k] + (pos + i) * step[k], cute.make_layout(1))[0]
            regs.append(r)
        return regs, inside

    @cute.jit
    def store_window(at, regs, pos, length, step, live, inside):
        """Store each output's window of vec values at pos, the elements inside [0, length)."""
        for k in cutlass.range_constexpr(n_in, n_all):
            dst = at[k] + pos * step[k]
            if inside:
                aligned = vec * sizes[k]
                if cutlass.const_expr(steps[k] == 1 and vec > 1) and dst.toint() % aligned == 0:
                    cute.autovec_copy(regs[k - n_in], cute.make_tensor(dst.align(aligned), cute.make_layout(vec)))
                else:
                    cute.autovec_copy(regs[k - n_in], cute.make_tensor(dst, cute.make_layout(vec, stride=step[k])))
            elif live:
                for i in cutlass.range_constexpr(vec):
                    if in_line(pos + i, length):
                        cute.make_tensor(at[k] + (pos + i) * step[k], cute.make_layout(1))[0] = regs[k - n_in][i]

    @cute.jit
    def scan_window(state, regs, pos, length, live, p_out):
        """Fold the window at position pos of the line into state element by element, keeping
        the values to store at each (or, for a compact op, storing the element at its place in
        p_out[0]). Returns the state and the output registers."""
        outs = [cute.make_rmem_tensor(cute.make_layout(vec), types[k]) for k in range(n_in, n_all)]
        for i in cutlass.range_constexpr(vec):
            if live & in_line(pos + i, length):
                xs = tuple(load(regs[k][i], k) for k in range(n_in))
                before = state
                state = op.update(state, xs, pos + i)
                if cutlass.const_expr(op.compact):
                    if regs[1][i] != 0:
                        cute.make_tensor(p_out[0] + Int32(before[0]), cute.make_layout(1))[0] = regs[0][i]
                else:
                    values = op.finish(state)
                    for k in cutlass.range_constexpr(n_out):
                        outs[k][i] = values[k].to(types[n_in + k])
        return state, outs

    @cute.jit
    def fold_chunks(p_work, by, at):
        """The state of the chunks before chunk by, from the workspace entries at, at + stride, ..."""
        state = op.init()
        for c in range(by):
            state = op.combine(state, tuple(cute.make_tensor(p_work[k] + at[0] + c * at[1], cute.make_layout(1))[0]
                                            for k in range(n_parts)))
        return state

    @cute.jit
    def team_scan(s, tidx, smem_buffers):
        """The state of the lanes before this one in its team, and the team's total."""
        width = min(tx, 32)
        wl = tidx % width
        incl = s
        for b in cutlass.range_constexpr(width.bit_length() - 1):
            other = tuple(type(v)(cute.arch.shuffle_sync_up(v, 1 << b)) for v in incl)
            incl = choose(wl >= (1 << b), op.combine(other, incl), incl)
        excl = choose(wl == 0, op.init(), tuple(type(v)(cute.arch.shuffle_sync_up(v, 1)) for v in incl))
        last = (tidx % 32) - wl + width - 1
        total = tuple(type(v)(cute.arch.shuffle_sync(v, last)) for v in incl)
        if cutlass.const_expr(tx > 32):
            if tidx % 32 == 0:
                for k in cutlass.range_constexpr(n_parts):
                    smem_buffers[k][tidx // 32] = total[k]
            cute.arch.sync_threads()
            warps = tx // 32
            first, mine = (tidx // tx) * warps, tidx // 32
            before, total = op.init(), op.init()
            for w in cutlass.range_constexpr(warps):
                v = tuple(b[first + w] for b in smem_buffers)
                before = choose(first + w < mine, op.combine(before, v), before)
                total = op.combine(total, v)
            excl = op.combine(before, excl)
            cute.arch.sync_threads()  # before the next tile writes the buffers
        return excl, total

    @cute.jit
    def inner(p_in, p_out, p_work, kept_shape, kept_strides, line_shape, line_strides, chunk, phase):
        """phase: "scan" for an unsplit scan, "totals" for a split's first kernel, "after" for
        its second. chunk is the number of windows per chunk, a multiple of tx * per."""
        tidx, _, _ = cute.arch.thread_idx()
        bidx, by, _ = cute.arch.block_idx()
        lane, line = tidx % tx, bidx * (BLOCK // tx) + tidx // tx
        n_lines, length = dim_size(kept_shape), dim_size(line_shape)
        ok = line < n_lines
        p_all = p_in + p_out
        at = [p + cute.make_layout(kept_shape, stride=kept_strides[k])(line) for k, p in enumerate(p_all)]
        step = [line_strides[k][0] if steps[k] is None else steps[k] for k in range(n_all)]
        if cutlass.const_expr(n_line > 1):  # vec is 1: each element's offset from the line's layout
            lines = [cute.make_layout(line_shape, stride=line_strides[k]) for k in range(n_all)]
        shift = Int32(0)
        if cutlass.const_expr(vec > 1):
            shift = align_shift(at[0], 0)
        n_win = (length + vec - 1) // vec + (1 if vec > 1 else 0)
        w0 = by * chunk
        w1 = cutlass.min(w0 + chunk, n_win) if cutlass.const_expr(split) else n_win
        tile = tx * per

        smem = cutlass.memory.SmemAllocator()
        buffers = [smem.allocate_tensor(t, cute.make_layout(BLOCK // 32), byte_alignment=16) for t in op.state]
        carry = op.init()
        if cutlass.const_expr(phase == "after"):
            carry = fold_chunks(p_work, by, (cutlass.min(line, n_lines - 1), n_lines))
        for t in range((w1 - w0 + tile - 1) // tile):
            first = w0 + t * tile + lane * per
            regs = []
            total = op.init()
            for j in cutlass.range_constexpr(per):
                live = ok & (first + j < w1)
                pos = (first + j) * vec - shift
                if cutlass.const_expr(n_line > 1):
                    r, _ = load_window([a + lines[k](pos) for k, a in enumerate(at)], 0, length - pos, [0] * n_all, live)
                else:
                    r, _ = load_window(at, pos, length, step, live)
                regs.append(r)
                for i in cutlass.range_constexpr(vec):
                    if live & in_line(pos + i, length):
                        total = op.update(total, tuple(load(r[k][i], k) for k in range(n_in)), pos + i)
            excl, tile_total = team_scan(total, tidx, buffers)
            if cutlass.const_expr(phase != "totals"):
                state = op.combine(carry, excl)
                for j in cutlass.range_constexpr(per):
                    live = ok & (first + j < w1)
                    pos = (first + j) * vec - shift
                    state, outs = scan_window(state, regs[j], pos, length, live, p_out)
                    if cutlass.const_expr(not op.compact):
                        if cutlass.const_expr(n_line > 1):
                            dst = [a + lines[k](pos) for k, a in enumerate(at)]
                            store_window(dst, outs, 0, length - pos, [0] * n_all, live, False)
                        else:
                            inside = live & (pos >= 0) & (pos + vec <= length)
                            store_window(at, outs, pos, length, step, live, inside)
            carry = op.combine(carry, tile_total)
        if cutlass.const_expr(phase == "totals"):
            if ok & (lane == 0):
                for k in cutlass.range_constexpr(n_parts):
                    cute.make_tensor(p_work[k] + by * n_lines + line, cute.make_layout(1))[0] = carry[k]

    @cute.jit
    def outer(p_in, p_out, p_work, kept_shape, kept_strides, line_shape, line_strides, chunk, phase):
        """chunk is the number of elements of the line per chunk."""
        tidx, _, _ = cute.arch.thread_idx()
        bidx, by, _ = cute.arch.block_idx()
        kept_len, n_rows = kept_shape[0], dim_size(kept_shape[1:])
        length = dim_size(line_shape)
        n_win = (kept_len + vec - 1) // vec + (1 if vec > 1 else 0)
        t = bidx * BLOCK + tidx
        row = t // n_win
        ok = row < n_rows
        p_all = p_in + p_out
        at = [p + cute.make_layout(kept_shape, stride=kept_strides[k])(row * kept_len) for k, p in enumerate(p_all)]
        step = [kept_strides[k][0] if steps[k] is None else steps[k] for k in range(n_all)]
        pos = (t % n_win) * vec
        if cutlass.const_expr(vec > 1):
            pos -= align_shift(at[0], 0)
        lines = [cute.make_layout(line_shape, stride=line_strides[k]) for k in range(n_all)]
        n_cols = n_rows * kept_len
        col = cutlass.min(row, n_rows - 1) * kept_len + pos  # the workspace entry of element 0 of the window

        states = [cute.make_rmem_tensor(cute.make_layout(vec), s) for s in op.state]
        for i in cutlass.range_constexpr(vec):
            state = op.init()
            if cutlass.const_expr(phase == "after"):
                if in_line(pos + i, kept_len):
                    state = fold_chunks(p_work, by, (col + i, n_cols))
            put(states, i, state)
        p0 = by * chunk
        p1 = cutlass.min(p0 + chunk, length) if cutlass.const_expr(split) else length
        if ok:
            for p in range(p0, p1):
                here = [a + lines[k](p) for k, a in enumerate(at)]
                regs, inside = load_window(here, pos, kept_len, step, True)
                outs = [cute.make_rmem_tensor(cute.make_layout(vec), types[k]) for k in range(n_in, n_all)]
                for i in cutlass.range_constexpr(vec):
                    if inside | in_line(pos + i, kept_len):
                        before = get(states, i)
                        state = op.update(before, tuple(load(regs[k][i], k) for k in range(n_in)), p)
                        put(states, i, state)
                        values = op.finish(state)
                        for k in cutlass.range_constexpr(n_out):
                            outs[k][i] = values[k].to(types[n_in + k])
                if cutlass.const_expr(phase != "totals"):
                    store_window(here, outs, pos, kept_len, step, True, inside)
            if cutlass.const_expr(phase == "totals"):
                for i in cutlass.range_constexpr(vec):
                    if in_line(pos + i, kept_len):
                        for k in cutlass.range_constexpr(n_parts):
                            cute.make_tensor(p_work[k] + by * n_cols + col + i, cute.make_layout(1))[0] = states[k][i]

    body = inner if mode == "inner" else outer

    @cute.kernel
    def scan_kernel(p_in: tuple, p_out: tuple, p_work: tuple, kept_shape: tuple, kept_strides: tuple,
                    line_shape: tuple, line_strides: tuple, chunk: Int32):
        body(p_in, p_out, p_work, kept_shape, kept_strides, line_shape, line_strides, chunk,
             "after" if split else "scan")

    @cute.kernel
    def totals_kernel(p_in: tuple, p_out: tuple, p_work: tuple, kept_shape: tuple, kept_strides: tuple,
                      line_shape: tuple, line_strides: tuple, chunk: Int32):
        body(p_in, p_out, p_work, kept_shape, kept_strides, line_shape, line_strides, chunk, "totals")

    @cute.jit
    def launch(p_in: tuple, p_out: tuple, p_work: tuple, kept_shape: tuple, kept_strides: tuple, line_shape: tuple,
               line_strides: tuple, chunk: Int32, chunks: Int32, stream: cuda.CUstream):
        args = (p_in, p_out, p_work, kept_shape, kept_strides, line_shape, line_strides, chunk)
        if cutlass.const_expr(mode == "inner"):
            blocks = (dim_size(kept_shape) + BLOCK // tx - 1) // (BLOCK // tx)
        else:
            n_win = (kept_shape[0] + vec - 1) // vec + (1 if vec > 1 else 0)
            blocks = (dim_size(kept_shape[1:]) * n_win + BLOCK - 1) // BLOCK
        if cutlass.const_expr(split):
            totals_kernel(*args).launch(grid=(blocks, chunks, 1), block=(BLOCK, 1, 1), stream=stream)
        scan_kernel(*args).launch(grid=(blocks, chunks, 1), block=(BLOCK, 1, 1), stream=stream)

    def ptrs(ts):  # placeholders to compile with
        return tuple(make_ptr(t, 4096, cute.AddressSpace.gmem, assumed_align=max(t.width // 8, 1)) for t in ts)

    one = Int32(1)
    kept, line = (one,) * n_kept, (one,) * n_line
    return cute.compile(launch, ptrs(types[:n_in]), ptrs(types[n_in:]), ptrs(op.state), kept, (kept,) * n_all, line,
                        (line,) * n_all, one, one, cuda.CUstream(0))


def scan_builder(op, *inputs: torch.Tensor, dim: int | None, outs_like: tuple) -> Callable:
    """The kernel that scans inputs[0] (and its other inputs, which broadcast to its shape)
    along dim, or along every dim in row-major order if dim is None. outs_like (meta tensors
    are fine) gives each output's shape, strides and dtype in torch's order; each has the
    input's shape, except a compact op's one 1-D output. Returns fn(*inputs, out=), where out
    is the tuple of outputs."""
    if op.narrow is not None and all(o.dtype != torch.float32 for o in outs_like):
        op = op.narrow
    x = inputs[0]
    shape = tuple(torch.broadcast_shapes(*(t.shape for t in inputs)))
    views = [t.broadcast_to(shape) for t in inputs]
    for t in views + list(outs_like):
        assert t.dtype in (torch.bfloat16, torch.float16, torch.float32, torch.bool, torch.int64), f"{t.dtype} is not supported"
    assert x.numel() < 2**31  # the kernels index with 32-bit integers
    if op.compact:
        (out,) = outs_like
        assert out.dim() == 1 and out.stride(0) == 1 and out.dtype == x.dtype
        full = views
    else:
        assert all(tuple(o.shape) == shape for o in outs_like)
        full = views + list(outs_like)
    line_dims = list(range(len(shape))) if dim is None else [dim % max(len(shape), 1)]
    kept_dims = [d for d in range(len(shape)) if d not in line_dims]
    st = [t.stride() for t in full] + [(0,) * len(shape)] * (len(outs_like) if op.compact else 0)

    def group(ds):
        n, s = merge_dims([shape[d] for d in ds], [[t[d] for d in ds] for t in st])
        return tuple(reversed(n)), tuple(tuple(reversed(t)) for t in s)

    line_n, line_st = group(line_dims)  # in row-major order, as torch counts the position along the line
    kept_n, kept_st = group(sorted(kept_dims, key=lambda d: -abs(st[0][d])))
    n_lines, length = prod(kept_n), prod(line_n)

    if op.compact or len(line_n) > 1 or line_st[0][0] == 1 or (kept_st[0][0] != 1 and abs(line_st[0][0]) <= abs(kept_st[0][0])):
        mode, axis, axis_len = "inner", [s[0] for s in line_st], length
        if len(line_n) > 1:
            axis = [None] * len(st)
    else:
        mode, axis, axis_len = "outer", [s[0] for s in kept_st], kept_n[0]
    sizes = [t.element_size() for t in full]
    unit = [size for size, s in zip(sizes, axis) if s == 1]
    vec = VECTOR_BYTES // max(unit) if axis[0] == 1 and axis_len > 1 else 1
    steps = tuple(s if s in (0, 1) else None for s in axis)

    sms = torch.cuda.get_device_properties(x.device).multi_processor_count if x.is_cuda else CPU_SMS
    target = 8 * sms  # blocks that keep the card busy
    n_win = -(-axis_len // vec) + (1 if vec > 1 else 0)
    if mode == "inner":
        tx = min(BLOCK, pow2_ceil(n_win))
        per = PER if n_win >= PER * tx else 1
        blocks = -(-n_lines // (BLOCK // tx))
        chunks = min(-(-target // max(blocks, 1)), n_win // (4 * tx * per), MAX_CHUNKS)
        tile = tx * per
        chunk = -(-n_win // max(chunks, 1))
        chunk = -(-chunk // tile) * tile  # windows per chunk, whole tiles
    else:
        tx, per = BLOCK, 1
        blocks = -(-(n_lines // max(axis_len, 1) * n_win) // BLOCK)
        chunks = min(-(-target // max(blocks, 1)), length // 64, MAX_CHUNKS)
        chunk = -(-length // max(chunks, 1))
    chunks = -(-(n_win if mode == "inner" else length) // max(chunk, 1)) if chunks > 1 else 1
    work = [torch.empty(max(chunks * n_lines, 1), dtype=STATE_DTYPES[t], device=x.device) for t in op.state]
    for k in range(len(st)):  # the furthest element of every tensor is within 32-bit offsets
        assert sum((n - 1) * abs(a) for n, a in zip(kept_n + line_n, kept_st[k] + line_st[k])) < 2**31

    compiled = compile_kernels(op, tuple(t.dtype for t in views), tuple(o.dtype for o in outs_like), mode, vec, tx,
                               per, steps, len(kept_n), len(line_n), chunks > 1)
    in_types = [element_type(t.dtype) for t in views]
    out_types = [element_type(o.dtype) for o in outs_like]
    layouts = [(o.shape, o.stride(), o.dtype) for o in outs_like]

    def kernel_wrapper(*xs: torch.Tensor, out: tuple) -> tuple:
        # The kernels get these layouts and do not check them against the tensors.
        outs = out if isinstance(out, tuple) else (out,)
        vs = [t.broadcast_to(shape) for t in xs]
        assert [(t.stride(), t.dtype) for t in vs] == [(t.stride(), t.dtype) for t in views]
        assert [(o.shape, o.stride(), o.dtype) for o in outs] == layouts
        if n_lines * length == 0:
            return out
        # only element alignment is promised; the kernels check the rest at run time
        p_in = tuple(make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=t.element_size())
                     for t, e in zip(vs, in_types))
        p_out = tuple(make_ptr(e, o.data_ptr(), cute.AddressSpace.gmem, assumed_align=o.element_size())
                      for o, e in zip(outs, out_types))
        p_work = tuple(make_ptr(e, w.data_ptr(), cute.AddressSpace.gmem, assumed_align=4) for w, e in zip(work, op.state))
        compiled(p_in, p_out, p_work, kept_n, kept_st, line_n, line_st, chunk, chunks,
                 cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return kernel_wrapper
