"""Batched reduction: reduce a tensor along some of its dims with an op's combine function, and,
for a fused op, run an elementwise pass over each reduced row that uses the row's result
(softmax, layer_norm, rms_norm).

An op (sol_kernels/reduction_ops.py) keeps one state per output, a tuple of Float32 or Int32
parts. `update` folds one element into a state, `combine` merges two states and `finish` turns a
state into the values stored. Threads merge states in whatever order the launch gives, so
combine must be associative and commutative; for argmax that means a tie goes to the lower
index. Each element is widened to Float32 before update, so sums accumulate in float32.

Layout. The input's dims split into kept dims (one output each) and reduced dims. Within each
group, the dims are sorted by the first input's stride and neighbouring dims that every tensor
walks as one are merged, as in the elementwise builder, so a contiguous (A, B, C) reduced over
B and C has one reduced dim of B * C. Merged dims are passed innermost first. Then one of two
modes:

- inner, when the first input has stride 1 along the innermost reduced dim: a team of TX
  threads (a power of two) reduces one output. The innermost reduced dim is the row; any other
  reduced dims are walked one line at a time. Each line is cut into windows of `vec` elements
  aligned in the first input, and the team's threads take the windows in turn. A window inside
  the line loads one vector for each input whose address there is aligned, and element by
  element otherwise; the windows cut by the line's ends run element by element. Each thread
  keeps one state per element of a window, so a float32 sum's serial chains are short, and
  merges them in a tree at the end. The team then merges its states with warp shuffles, and
  through shared memory across warps.
- outer, when the first input has stride 1 along the innermost kept dim instead: each thread
  holds the states of `vec` neighbouring outputs along that dim, in a window aligned like the
  inner mode's, and walks the reduced elements, one vector load per element where the address
  is aligned. The TY threads of a block column share the reduced elements of the same outputs
  and merge through shared memory.

If the first input has stride 1 along no dim, the mode whose fast axis has the smaller stride
runs with vec = 1.

Split. When one block per output team would leave the card idle (a few outputs, each over many
elements), the reduced elements are split across `splits` blocks along grid y. Each block
writes its team's state to a workspace, and a second kernel merges the splits and finishes.

A fused op (one with an `epilogue`) runs in the inner mode with one line per row and no split.
After the team has merged its state, every thread of the team finishes it and writes the
full-size outputs over the row (one for most ops; add_rms_norm also writes the sum it
normalised). The first `cache` windows of each thread stay in registers
from the first pass; the rest are read again, which for long rows mostly hits L2. Only the
inputs the reduction reads are cached; the epilogue's others are read in the second pass.

A fused op may also sum terms of its epilogue over the rows into column outputs, as a norm's
backward does for the weight's gradient. Then each block takes rows in turn, and each thread
keeps the sums of its columns in registers, which needs the whole row cached and every row
aligned alike; where that fails the builder returns None and the caller makes two passes. A
block's teams add their sums through shared memory, each block writes its row of partial sums,
and a second kernel adds the blocks' rows in order.

Shapes, strides, addresses and the op's scalar parameters are run-time arguments, so one compile
serves every case with the same op, dtypes, mode, team shape, vector width, number of merged
dims, split flag, cache size and column outputs.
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

from sol_kernels.elementwise import CUTE_DTYPES, VECTOR_BYTES, merge_dims

BLOCK = 256      # threads per block
MAX_CACHE = 8    # windows per thread that a fused op keeps in registers between its two passes
MAX_SPLITS = 64
CPU_SMS = 36  # the RTX 5060 Ti's, so that a compile without a GPU builds the variants that card runs
STATE_DTYPES = {Float32: torch.float32, Int32: torch.int32}


def element_type(dtype: torch.dtype):
    """How a dtype is stored; argmax's int64 indices are the one integer output."""
    return cutlass.Int64 if dtype == torch.int64 else CUTE_DTYPES[dtype]


def pow2_ceil(n: int) -> int:
    return 1 << max(n - 1, 0).bit_length()


def dim_size(shape) -> Int32:
    n = Int32(1)
    for s in shape:
        n = n * s
    return n


@lru_cache(maxsize=None)
def compile_kernels(op, full_dtypes: tuple, row_dtypes: tuple, col_dtypes: tuple, mode: str, vec: int, tx: int,
                    ty: int, steps: tuple, n_kept: int, n_red: int, split: bool, cache: int, n_params: int,
                    col_blocks: int):
    """The kernels for one variant. full_dtypes are the dtypes of the full-size tensors: the
    inputs, then a fused op's outputs; row_dtypes those of the outputs with one element per
    kept coordinate, col_dtypes those of the column outputs. steps holds each full-size tensor's
    stride along the vector axis where it is static (0 or 1; None for any other stride).
    col_blocks is how many blocks an op with column sums launches at most. Returns the compiled
    launch of the main kernel and, for a split, the kernel that merges the splits, or for
    column sums, the kernel that adds the blocks' partial sums."""
    full_types = [element_type(d) for d in full_dtypes]
    full_sizes = [torch.empty(0, dtype=d).element_size() for d in full_dtypes]
    row_types = [element_type(d) for d in row_dtypes]
    col_types = [element_type(d) for d in col_dtypes]
    n_full, n_row, n_parts, n_col = len(full_types), len(row_types), len(op.state), len(col_types)
    fused = op.epilogue is not None
    n_in = n_full - op.full_outputs if fused else n_full
    threads = tx * ty

    def load(x, k):
        """An element of input k as the Float32 that update takes; a bool is 0 or 1."""
        if cutlass.const_expr(full_dtypes[k] == torch.bool):
            return cutlass.select_(x != 0, Float32(1.0), Float32(0.0))
        return x.to(Float32)

    @cute.jit
    def new_states(n: cutlass.Constexpr):
        """Registers for n states, one tensor per part, each set to the op's identity."""
        regs = [cute.make_rmem_tensor(cute.make_layout(n), t) for t in op.state]
        for j in cutlass.range_constexpr(n):
            put(regs, j, op.init())
        return regs

    def get(regs, j):
        return tuple(r[j] for r in regs)

    @cute.jit
    def put(regs, j, state):
        for k in cutlass.range_constexpr(n_parts):
            regs[k][j] = state[k]

    @cute.jit
    def store_rows(ptrs, values):
        """Store the first n_row finished values to the row outputs at ptrs."""
        for k in cutlass.range_constexpr(n_row):
            cute.make_tensor(ptrs[k], cute.make_layout(1))[0] = values[k].to(row_types[k])

    def in_line(p, length):
        return (p >= 0) & (p < length)

    def align_shift(p, k):
        """How many elements of tensor k p lies past a vec-aligned address."""
        return Int32((p.toint() // full_sizes[k]) % vec)

    @cute.jit
    def load_window(starts, pos, length, step, lo: cutlass.Constexpr, n: cutlass.Constexpr):
        """Registers holding the window of vec elements at pos of full-size tensors lo to n - 1
        (None for those below lo), and whether the window lies wholly inside [0, length).
        Elements outside stay unset."""
        inside = (pos >= 0) & (pos + vec <= length)
        regs = [None] * lo
        for k in cutlass.range_constexpr(lo, n):
            r = cute.make_rmem_tensor(cute.make_layout(vec), full_types[k])
            src = starts[k] + pos * step[k]
            if cutlass.const_expr(steps[k] == 0):
                # a tensor broadcast along the axis, such as cross-entropy's target: one load,
                # where a strided copy would load the same element vec times
                v = cute.make_tensor(src, cute.make_layout(1))[0]
                for i in cutlass.range_constexpr(vec):
                    r[i] = v
            else:
                if inside:
                    aligned = vec * full_sizes[k]
                    if cutlass.const_expr(steps[k] == 1 and vec > 1) and src.toint() % aligned == 0:
                        cute.autovec_copy(cute.make_tensor(src.align(aligned), cute.make_layout(vec)), r)
                    else:
                        cute.autovec_copy(cute.make_tensor(src, cute.make_layout(vec, stride=step[k])), r)
                else:
                    for i in cutlass.range_constexpr(vec):
                        if in_line(pos + i, length):
                            r[i] = cute.make_tensor(starts[k] + (pos + i) * step[k], cute.make_layout(1))[0]
            regs.append(r)
        return regs, inside

    @cute.jit
    def fold_window(states, at, pos, row_len, step, index, n: cutlass.Constexpr):
        """Load the window at pos of the first n full-size tensors and fold element i of it, if
        inside the row, into state i. Returns the window's registers."""
        regs, inside = load_window(at, pos, row_len, step, 0, n)
        for i in cutlass.range_constexpr(vec):
            if inside | in_line(pos + i, row_len):
                fold(states, i, regs, i, index + (pos + i) * step[n_full])
        return regs

    @cute.jit
    def fold(states, j, regs, i, index):
        xs = tuple(load(regs[k][i], k) for k in range(op.reduce_inputs))
        put(states, j, op.update(get(states, j), xs, index))

    @cute.jit
    def merge_vec(states):
        """Merge the vec states into state 0, in a tree."""
        for b in cutlass.range_constexpr(vec.bit_length() - 1):
            h = vec >> (b + 1)
            for j in cutlass.range_constexpr(h):
                put(states, j, op.combine(get(states, j), get(states, j + h)))

    @cute.jit
    def merge_lanes(states, width: cutlass.Constexpr):
        """Merge state 0 across groups of `width` neighbouring lanes; every lane gets the result."""
        for b in cutlass.range_constexpr(width.bit_length() - 1):
            s = get(states, 0)
            put(states, 0, op.combine(s, tuple(cute.arch.shuffle_sync_bfly(v, 1 << b) for v in s)))

    @cute.kernel
    def inner_kernel(p_full: tuple, p_row: tuple, p_work: tuple, p_part: tuple, kept_shape: tuple,
                     kept_strides: tuple, red_shape: tuple, red_strides: tuple, count: Float32, params: tuple):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, by, _ = cute.arch.block_idx()
        blocks, splits, _ = cute.arch.grid_dim()
        args = (p_full, p_row, p_work, kept_shape, kept_strides, red_shape, red_strides, count, params)
        # only the inputs the reduction reads; an epilogue's other inputs (a norm's weight and
        # bias, the same for every row) are read again in the second pass, mostly from L1
        cached = [cute.make_rmem_tensor(cute.make_layout((vec, max(cache, 1))), full_types[k])
                  for k in range(op.reduce_inputs)]
        if cutlass.const_expr(n_col == 0):
            reduce_row(bidx * ty + tidx // tx, cached, None, *args)
        else:
            # the column sums over the rows this team does, for the cached windows, which are
            # the same columns in every row
            sums = [cute.make_rmem_tensor(cute.make_layout((vec, cache)), Float32) for _ in range(n_col)]
            for k in cutlass.range_constexpr(n_col):
                for j in cutlass.range_constexpr(cache):
                    for i in cutlass.range_constexpr(vec):
                        sums[k][i, j] = Float32(0.0)
            # each block takes the next ty rows in turn
            for first in range(bidx * ty, dim_size(kept_shape), blocks * ty):
                reduce_row(first + tidx // tx, cached, sums, *args)
                if cutlass.const_expr(tx > 32):
                    cute.arch.sync_threads()  # before the next row writes the team's shared buffers
            store_sums(p_full[0], p_part, sums, by * tx + tidx % tx, splits * tx, red_shape[0])

    @cute.jit
    def reduce_row(c, cached, sums, p_full: tuple, p_row: tuple, p_work: tuple, kept_shape: tuple,
                   kept_strides: tuple, red_shape: tuple, red_strides: tuple, count: Float32, params: tuple):
        """Reduce output c with this thread's team and, for a fused op, write its row."""
        tidx, _, _ = cute.arch.thread_idx()
        _, by, _ = cute.arch.block_idx()
        _, splits, _ = cute.arch.grid_dim()
        lane, team = by * tx + tidx % tx, splits * tx
        n_out = dim_size(kept_shape)
        row_len, n_lines = red_shape[0], dim_size(red_shape[1:])
        # each tensor's stride along the row, static where it is 0 or 1
        step = [red_strides[k][0] if steps[k] is None else steps[k] for k in range(n_full)] + [red_strides[n_full][0]]
        starts = [p + cute.make_layout(kept_shape, stride=kept_strides[k])(c) for k, p in enumerate(p_full)]
        lines = [cute.make_layout(red_shape, stride=red_strides[k]) for k in range(n_full + 1)]  # the last gives indices

        # one state per element of a window, so that a sum's serial chains are vec times shorter
        states = new_states(vec)
        if c < n_out:
            for line in range(n_lines):
                at = [s + lines[k](line * row_len) for k, s in enumerate(starts)]
                index = lines[-1](line * row_len)
                shift = align_shift(at[0], 0)
                n_win = (row_len + shift + vec - 1) // vec
                for j in cutlass.range_constexpr(cache):  # only a fused op caches; it has one line
                    if lane + j * team < n_win:
                        regs_c = fold_window(states, at, (lane + j * team) * vec - shift, row_len, step, index,
                                             op.reduce_inputs)
                        for k in cutlass.range_constexpr(op.reduce_inputs):
                            for i in cutlass.range_constexpr(vec):
                                cached[k][i, j] = regs_c[k][i]
                for w in range(lane + cache * team, n_win, team):
                    fold_window(states, at, w * vec - shift, row_len, step, index, op.reduce_inputs)

        # merge the thread's states pairwise, then the team: across lanes in a warp, then across
        # the team's warps
        merge_vec(states)
        merge_lanes(states, min(tx, 32))
        if cutlass.const_expr(tx > 32):
            smem = cutlass.memory.SmemAllocator()
            buffers = [smem.allocate_tensor(t, cute.make_layout(BLOCK // 32), byte_alignment=16) for t in op.state]
            if tidx % 32 == 0:
                for k in cutlass.range_constexpr(n_parts):
                    buffers[k][tidx // 32] = states[k][0]
            cute.arch.sync_threads()
            warps = tx // 32
            for k in cutlass.range_constexpr(n_parts):
                states[k][0] = buffers[k][(tidx // tx) * warps + tidx % warps]
            merge_lanes(states, warps)

        if c < n_out:
            if cutlass.const_expr(split):
                if tidx % tx == 0:
                    for k in cutlass.range_constexpr(n_parts):
                        cute.make_tensor(p_work[k] + by * n_out + c, cute.make_layout(1))[0] = states[k][0]
            else:
                values = op.finish(get(states, 0), count, params)
                if tidx % tx == 0:
                    store_rows([p + cute.make_layout(kept_shape, stride=kept_strides[n_full + k])(c)
                                for k, p in enumerate(p_row[:n_row])], values)
                if cutlass.const_expr(fused):
                    shift = align_shift(starts[0], 0)
                    write_row(starts, values, lane, team, row_len, shift, step, cached, sums, params)

    @cute.jit
    def store_sums(p_first, p_part, sums, lane, team, row_len):
        """Add up the column sums of the block's ty teams, which cover the same columns, and
        store them as the block's row of partial sums."""
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        if cutlass.const_expr(ty > 1):
            smem = cutlass.memory.SmemAllocator()
            team_sums = [smem.allocate_tensor(Float32, cute.make_layout((vec, cache, BLOCK)), byte_alignment=16)
                         for _ in range(n_col)]
            for k in cutlass.range_constexpr(n_col):
                for j in cutlass.range_constexpr(cache):
                    for i in cutlass.range_constexpr(vec):
                        team_sums[k][i, j, tidx] = sums[k][i, j]
            cute.arch.sync_threads()
            for k in cutlass.range_constexpr(n_col):
                for y in cutlass.range_constexpr(1, ty):
                    for j in cutlass.range_constexpr(cache):
                        for i in cutlass.range_constexpr(vec):
                            sums[k][i, j] = sums[k][i, j] + team_sums[k][i, j, y * tx + tidx % tx]
        if tidx < tx:
            # every row starts at the same offset from an aligned address (the builder checks)
            shift = align_shift(p_first, 0)
            n_win = (row_len + shift + vec - 1) // vec
            for j in cutlass.range_constexpr(cache):
                if lane + j * team < n_win:
                    for i in cutlass.range_constexpr(vec):
                        col = (lane + j * team) * vec - shift + i
                        if in_line(col, row_len):
                            for k in cutlass.range_constexpr(n_col):
                                cute.make_tensor(p_part[k] + bidx * row_len + col, cute.make_layout(1))[0] = sums[k][i, j]

    @cute.jit
    def write(starts, regs, values, pos, row_len, step, params, sums, j: cutlass.Constexpr):
        """A fused op's outputs over one window: epilogue(xs, values, params) per element, one
        value per full-size output, or a single value for one output. The op's column terms
        are added to the sums of cached window j."""
        inside = (pos >= 0) & (pos + vec <= row_len)
        ys = [cute.make_rmem_tensor(cute.make_layout(vec), full_types[k]) for k in range(n_in, n_full)]
        for i in cutlass.range_constexpr(vec):
            xs = tuple(load(regs[k][i], k) for k in range(n_in))
            out = op.epilogue(xs, values, params)
            out = out if isinstance(out, tuple) else (out,)
            for o in cutlass.range_constexpr(n_full - n_in):
                ys[o][i] = out[o].to(full_types[n_in + o])
            if cutlass.const_expr(n_col > 0 and j >= 0):
                terms = op.columns(xs, values, params)
                for k in cutlass.range_constexpr(n_col):
                    # an element outside the row holds whatever its register held
                    sums[k][i, j] = sums[k][i, j] + cutlass.select_(inside | in_line(pos + i, row_len),
                                                                    Float32(terms[k]), Float32(0.0))
        for o in cutlass.range_constexpr(n_full - n_in):
            store(ys[o], starts[n_in + o], step[n_in + o], vec * full_sizes[n_in + o], steps[n_in + o] == 1,
                  inside, pos, row_len)

    @cute.jit
    def store(y, start, step_k, aligned: cutlass.Constexpr, unit: cutlass.Constexpr, inside, pos, row_len):
        """Store the window y at pos of one full-size output."""
        dst = start + pos * step_k
        if inside:
            if cutlass.const_expr(unit and vec > 1) and dst.toint() % aligned == 0:
                cute.autovec_copy(y, cute.make_tensor(dst.align(aligned), cute.make_layout(vec)))
            else:
                cute.autovec_copy(y, cute.make_tensor(dst, cute.make_layout(vec, stride=step_k)))
        else:
            for i in cutlass.range_constexpr(vec):
                if in_line(pos + i, row_len):
                    cute.make_tensor(start + (pos + i) * step_k, cute.make_layout(1))[0] = y[i]

    @cute.jit
    def write_row(starts, values, lane, team, row_len, shift, step, cached, sums, params):
        """A fused op's output over the row, from the cached windows and then the rest."""
        n_win = (row_len + shift + vec - 1) // vec
        for j in cutlass.range_constexpr(cache):
            if lane + j * team < n_win:
                pos = (lane + j * team) * vec - shift
                regs_c, _ = load_window(starts, pos, row_len, step, op.reduce_inputs, n_in)
                for k in cutlass.range_constexpr(op.reduce_inputs):
                    regs_c[k] = cute.make_rmem_tensor(cute.make_layout(vec), full_types[k])
                    for i in cutlass.range_constexpr(vec):
                        regs_c[k][i] = cached[k][i, j]
                write(starts, regs_c, values, pos, row_len, step, params, sums, j)
        for w in range(lane + cache * team, n_win, team):  # none for an op with column sums
            regs, _ = load_window(starts, w * vec - shift, row_len, step, 0, n_in)
            write(starts, regs, values, w * vec - shift, row_len, step, params, sums, -1)

    @cute.kernel
    def outer_kernel(p_full: tuple, p_row: tuple, p_work: tuple, kept_shape: tuple, kept_strides: tuple,
                     red_shape: tuple, red_strides: tuple, count: Float32, params: tuple):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, by, _ = cute.arch.block_idx()
        _, splits, _ = cute.arch.grid_dim()
        col, lane = tidx % tx, tidx // tx
        lane, team = by * ty + lane, splits * ty
        # the kept dims as lines along the innermost kept dim, each cut into windows
        kept_len, n_lines = kept_shape[0], dim_size(kept_shape[1:])
        n_win = (kept_len + vec - 1) // vec + (1 if vec > 1 else 0)
        t = bidx * tx + col
        line = t // n_win
        step = [kept_strides[k][0] if steps[k] is None else steps[k] for k in range(n_full)]
        starts = [p + cute.make_layout(kept_shape, stride=kept_strides[k])(line * kept_len) for k, p in enumerate(p_full)]
        pos = (t % n_win) * vec
        if cutlass.const_expr(vec > 1):
            pos -= align_shift(starts[0], 0)
        reduced = [cute.make_layout(red_shape, stride=red_strides[k]) for k in range(n_full + 1)]

        states = new_states(vec)
        if line < n_lines:
            for r in range(lane, dim_size(red_shape), team):
                regs, inside = load_window([s + reduced[k](r) for k, s in enumerate(starts)], pos, kept_len, step,
                                           0, op.reduce_inputs)
                for i in cutlass.range_constexpr(vec):
                    if inside | in_line(pos + i, kept_len):
                        fold(states, i, regs, i, reduced[-1](r))

        # merge the TY threads that share these outputs
        smem = cutlass.memory.SmemAllocator()
        buffers = [smem.allocate_tensor(t, cute.make_layout((vec, threads)), byte_alignment=16) for t in op.state]
        for k in cutlass.range_constexpr(n_parts):
            for i in cutlass.range_constexpr(vec):
                buffers[k][i, tidx] = states[k][i]
        cute.arch.sync_threads()
        if (tidx < tx) & (line < n_lines):
            for y in cutlass.range_constexpr(1, ty):
                for i in cutlass.range_constexpr(vec):
                    put(states, i, op.combine(get(states, i), tuple(b[i, y * tx + col] for b in buffers)))
            for i in cutlass.range_constexpr(vec):
                if in_line(pos + i, kept_len):
                    if cutlass.const_expr(split):
                        c = line * kept_len + pos + i
                        for k in cutlass.range_constexpr(n_parts):
                            cute.make_tensor(p_work[k] + by * n_lines * kept_len + c, cute.make_layout(1))[0] = states[k][i]
                    else:
                        store_rows([p + cute.make_layout(kept_shape, stride=kept_strides[n_full + k])(line * kept_len)
                                    + (pos + i) * kept_strides[n_full + k][0] for k, p in enumerate(p_row[:n_row])],
                                   op.finish(get(states, i), count, params))

    @cute.kernel
    def merge_kernel(p_row: tuple, p_work: tuple, kept_shape: tuple, kept_strides: tuple, count: Float32,
                     params: tuple, splits: Int32):
        """Merge the splits' states of each output, finish and store."""
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        c = bidx * BLOCK + tidx
        n_out = dim_size(kept_shape)
        if c < n_out:
            states = new_states(1)
            for s in range(splits):
                part = tuple(cute.make_tensor(p + s * n_out + c, cute.make_layout(1))[0] for p in p_work)
                put(states, 0, op.combine(get(states, 0), part))
            store_rows([p + cute.make_layout(kept_shape, stride=kept_strides[n_full + k])(c) for k, p in enumerate(p_row[:n_row])],
                       op.finish(get(states, 0), count, params))

    @cute.kernel
    def column_kernel(p_part: tuple, p_col: tuple, row_len: Int32, blocks: Int32):
        """Add the blocks' partial column sums, in block order, and store each column output."""
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        col = bidx * BLOCK + tidx
        if col < row_len:
            for k in cutlass.range_constexpr(n_col):
                total = Float32(0.0)
                for b in cutlass.range(blocks, unroll=8):
                    total = total + cute.make_tensor(p_part[k] + b * row_len + col, cute.make_layout(1))[0]
                cute.make_tensor(p_col[k] + col, cute.make_layout(1))[0] = total.to(col_types[k])

    @cute.jit
    def launch(p_full: tuple, p_row: tuple, p_work: tuple, p_part: tuple, p_col: tuple, kept_shape: tuple,
               kept_strides: tuple, red_shape: tuple, red_strides: tuple, count: Float32, params: tuple,
               splits: Int32, stream: cuda.CUstream):
        n_out = dim_size(kept_shape)
        if cutlass.const_expr(mode == "inner"):
            blocks = (n_out + ty - 1) // ty
            if cutlass.const_expr(n_col > 0):
                blocks = cutlass.min(blocks, col_blocks)
            inner_kernel(p_full, p_row, p_work, p_part, kept_shape, kept_strides, red_shape, red_strides, count,
                         params).launch(grid=(blocks, splits, 1), block=(BLOCK, 1, 1), stream=stream)
            if cutlass.const_expr(n_col > 0):
                column_kernel(p_part, p_col, red_shape[0], blocks).launch(
                    grid=((red_shape[0] + BLOCK - 1) // BLOCK, 1, 1), block=(BLOCK, 1, 1), stream=stream)
        else:
            n_win = (kept_shape[0] + vec - 1) // vec + (1 if vec > 1 else 0)
            blocks = (dim_size(kept_shape[1:]) * n_win + tx - 1) // tx
            outer_kernel(p_full, p_row, p_work, kept_shape, kept_strides, red_shape, red_strides, count,
                         params).launch(grid=(blocks, splits, 1), block=(threads, 1, 1), stream=stream)
        if cutlass.const_expr(split):
            merge_kernel(p_row, p_work, kept_shape, kept_strides, count, params, splits).launch(
                grid=((n_out + BLOCK - 1) // BLOCK, 1, 1), block=(BLOCK, 1, 1), stream=stream)

    # placeholders to compile with: any address will do, as the kernels are not specialized on alignment
    def ptrs(types):
        return tuple(make_ptr(t, 4096, cute.AddressSpace.gmem, assumed_align=t.width // 8) for t in types)

    one = Int32(1)
    kept, red = (one,) * n_kept, (one,) * n_red
    # a tuple argument cannot be empty, so softmax gets one unused row pointer, an op without
    # a split one workspace pointer per state part, an op without column sums one unused
    # pointer for its partial sums and its column outputs, and one without parameters a
    # parameter of 0
    return cute.compile(launch, ptrs(full_types), ptrs(row_types or [Float32]), ptrs(op.state),
                        ptrs([Float32] * max(n_col, 1)), ptrs(col_types or [Float32]), kept,
                        (kept,) * (n_full + n_row), red, (red,) * (n_full + 1), Float32(1.0),
                        (Float32(0.0),) * max(n_params, 1), one, cuda.CUstream(0))


def reduction_builder(op, *inputs: torch.Tensor, dims: tuple, outs_like: tuple, params: tuple = ()) -> Callable:
    """The kernel that reduces inputs[0] (and the op's other reduction inputs) over dims, a
    tuple of its dims. Every input broadcasts to inputs[0]'s shape. outs_like (meta tensors are
    fine) gives each output's shape, strides and dtype in torch's order: a fused op's full-size
    outputs first, then the outputs with one element per kept coordinate, with or without
    keepdim, then an op's column outputs. params are the op's scalar parameters. Returns
    fn(*inputs, out=), where out is the tuple of outputs, or None for an op with column sums
    whose rows don't fit the one-pass kernel."""
    x = inputs[0]
    shape = tuple(x.shape)
    fused = op.epilogue is not None
    n_full_out = op.full_outputs if fused else 0
    n_col = op.column_outputs
    full_like = [t.broadcast_to(shape) for t in inputs] + list(outs_like[:n_full_out])
    row_like = list(outs_like[n_full_out:len(outs_like) - n_col])
    col_like = list(outs_like[len(outs_like) - n_col:])
    for t in full_like + row_like + col_like:
        assert t.dtype in CUTE_DTYPES or t.dtype == torch.int64, f"{t.dtype} is not supported"
    assert tuple(full_like[-1].shape) == shape
    assert x.numel() < 2**31  # the kernels index with 32-bit integers
    kept_dims = [d for d in range(len(shape)) if d not in dims]

    def row_strides(o):
        """A row output's stride along each of x's dims: 0 along the reduced ones."""
        st = iter(o.stride())
        if o.dim() < len(shape):  # without keepdim, the reduced dims are gone
            return [0 if d in dims else next(st) for d in range(len(shape))]
        return [0 if d in dims else s for d, s in zip(range(len(shape)), st)]

    for o in row_like:  # without keepdim, or with it
        assert list(o.shape) in ([n for d, n in enumerate(shape) if d not in dims], [1 if d in dims else n for d, n in enumerate(shape)])
    full_st = [t.stride() for t in full_like]
    row_st = [row_strides(o) for o in row_like]
    # an element's index, as torch's argmax counts it: row-major over the reduced dims alone
    index_st = [prod(shape[e] for e in dims if e > d) if d in dims else 0 for d in range(len(shape))]

    def group(ds, strides):
        """Merged dims and strides of the dims ds, innermost first."""
        ds = sorted(ds, key=lambda d: -abs(full_st[0][d]))
        n, st = merge_dims([shape[d] for d in ds], [[s[d] for d in ds] for s in strides])
        return tuple(reversed(n)), tuple(tuple(reversed(s)) for s in st)

    kept_n, kept_st = group(kept_dims, full_st + row_st)
    red_n, red_st = group(dims, full_st + [index_st])
    n_out, n_red = prod(kept_n), prod(red_n)

    # the mode: which axis the threads walk with vector loads
    if fused or red_st[0][0] == 1 or (kept_st[0][0] != 1 and abs(red_st[0][0]) <= abs(kept_st[0][0])):
        mode, axis = "inner", [s[0] for s in red_st[:len(full_like)]]
        axis_len = red_n[0]
    else:
        mode, axis = "outer", [s[0] for s in kept_st[:len(full_like)]]
        axis_len = kept_n[0]
    sizes = [t.element_size() for t in full_like]
    vec = VECTOR_BYTES // max(size for size, s in zip(sizes, axis) if s == 1) if axis[0] == 1 and axis_len > 1 else 1
    steps = tuple(s if s in (0, 1) else None for s in axis)

    # the team shape, and whether to split the reduced elements across blocks
    sms = torch.cuda.get_device_properties(x.device).multi_processor_count if x.is_cuda else CPU_SMS
    target = 4 * sms  # blocks that keep the card busy
    windows = -(-axis_len // vec)
    if mode == "inner":
        tx = min(BLOCK, pow2_ceil(windows))
        ty = BLOCK // tx
        blocks = -(-n_out // ty)
        splits = min(-(-target // max(blocks, 1)), windows // (4 * tx))
    else:
        n_win = windows + (1 if vec > 1 else 0)
        tx = min(32, pow2_ceil(n_out // max(axis_len, 1) * n_win))
        ty = min(BLOCK // tx, pow2_ceil(n_red))
        blocks = -(-(n_out // max(axis_len, 1) * n_win) // tx)
        splits = min(-(-target // max(blocks, 1)), n_red // (4 * ty))
    splits = 1 if fused else max(1, min(splits, MAX_SPLITS))
    cache = min(MAX_CACHE, -(-windows // tx)) if fused else 0
    # the first input's offset from a vec-aligned address, which an op with column sums is
    # compiled for
    shift = x.data_ptr() // x.element_size() % vec
    if n_col:
        # One pass keeps each thread's column sums in registers, so every window of every row
        # must be cached, and every row must start at the same offset from an aligned address,
        # so that a thread has the same columns in every row.
        cache = -(-((axis_len + shift + vec - 1) // vec) // tx)
        if not (len(red_n) == 1 and n_out > 0 and windows > 0 and cache <= MAX_CACHE
                and all(s % vec == 0 for s in kept_st[0])):
            return None
        assert all(o.shape == (red_n[0],) and o.stride() == (1,) for o in col_like)
    col_blocks = target if n_col else 0
    work = [torch.empty(max(splits * n_out, 1), dtype=STATE_DTYPES[t], device=x.device) for t in op.state]
    # each block's partial column sums
    part = [torch.empty(max(col_blocks * axis_len, 1), dtype=torch.float32, device=x.device) for _ in range(max(n_col, 1))]
    # the furthest element of every tensor is within 32-bit offsets: a full-size tensor spans
    # the kept and the reduced dims, a row output the kept ones, and the index the reduced ones
    def span(n, st):
        return sum((m - 1) * abs(s) for m, s in zip(n, st))
    for k, st in enumerate(kept_st):
        assert span(kept_n, st) + (span(red_n, red_st[k]) if k < len(full_like) else 0) < 2**31
    assert span(red_n, red_st[-1]) < 2**31

    compiled = compile_kernels(op, tuple(t.dtype for t in full_like), tuple(o.dtype for o in row_like),
                               tuple(o.dtype for o in col_like), mode, vec, tx, ty, steps, len(kept_n), len(red_n),
                               splits > 1, cache, len(params), col_blocks)
    full_types = [element_type(t.dtype) for t in full_like]
    row_types = [element_type(o.dtype) for o in row_like]
    col_types = [element_type(o.dtype) for o in col_like]

    def kernel_wrapper(*xs: torch.Tensor, out: tuple) -> tuple:
        # The kernels get these layouts and do not check them against the tensors.
        outs = out if isinstance(out, tuple) else (out,)
        views = [t.broadcast_to(shape) for t in xs] + list(outs[:n_full_out])
        rows, cols = outs[n_full_out:len(outs) - n_col], outs[len(outs) - n_col:]
        assert [t.stride() for t in views] == full_st and [t.dtype for t in views] == [t.dtype for t in full_like]
        assert [(o.shape, o.stride(), o.dtype) for o in rows] == [(o.shape, o.stride(), o.dtype) for o in row_like]
        assert [(o.shape, o.stride(), o.dtype) for o in cols] == [(o.shape, o.stride(), o.dtype) for o in col_like]
        if n_out == 0:
            return out
        assert n_col == 0 or xs[0].data_ptr() // xs[0].element_size() % vec == shift
        # only element alignment is promised; the kernels check the rest at run time
        p_full = tuple(make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=t.element_size())
                       for t, e in zip(views, full_types))
        p_row = tuple(make_ptr(e, o.data_ptr(), cute.AddressSpace.gmem, assumed_align=o.element_size())
                      for o, e in zip(rows or work[:1], row_types or [Float32]))
        p_work = tuple(make_ptr(e, w.data_ptr(), cute.AddressSpace.gmem, assumed_align=4) for w, e in zip(work, op.state))
        p_part = tuple(make_ptr(Float32, w.data_ptr(), cute.AddressSpace.gmem, assumed_align=4) for w in part)
        p_col = tuple(make_ptr(e, o.data_ptr(), cute.AddressSpace.gmem, assumed_align=o.element_size())
                      for o, e in zip(cols or part, col_types or [Float32]))
        compiled(p_full, p_row, p_work, p_part, p_col, kept_n, kept_st, red_n, red_st, float(n_red), tuple(float(p) for p in params or (0.0,)),
                 splits, cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return kernel_wrapper
