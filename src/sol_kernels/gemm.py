"""GEMM: out[l] = epilogue(A[l] @ B[l], *extras) for a batch of matrices, with bf16 or fp16
inputs, a float32 accumulator, and the output in the inputs' dtype.

The tile path is the CuTe DSL example examples/python/CuTeDSL/cute/ampere/kernel/dense_gemm/
tensorop_gemm.py (v4.8.1). sm120's tensor cores take the warp-level mma.sync of sm80 (see
attention_fwd.py), so the Ampere design is the one that fits: cp.async loads into a multistage
pipeline of swizzled shared memory, ldmatrix into registers, and m16n8k16 mma.sync with a
float32 accumulator. Each CTA computes one tile of the output of one batch.

Changes from the example:
- shapes and strides are run-time values, so one compile serves every shape of a variant;
- A may be K- or M-contiguous and B K- or N-contiguous, as torch passes them; the output is
  N-contiguous, as torch allocates it;
- each tensor is loaded and stored with the widest vector, 8, 4, 2 or 1 elements, that divides
  its contiguous extent, its other strides and its address, so any M, N and K work and a vector
  never crosses an edge. cp.async takes 4 bytes or more, so a 1-element operand is copied with
  ordinary loads;
- the epilogue keeps the accumulator in float32 through shared memory and applies
  `epilogue(acc, *extras)` there, where each thread holds a vector of one output row. Each extra
  (addmm's C, a bias) is read through its own strides, 0 where it broadcasts;
- the tile, its stages and its warps come from a table tuned on the card (gemm_tiles.csv, by
  tools/tune_gemm.py with sol_kernels.tuner), keyed on M, N and K rounded to powers of 2 and on
  whether both operands load 8 elements at a time. A shape whose keys are not in the table takes
  the row nearest to them, and with no row for this GPU the two tiles below. Nothing is tuned
  when the kernel is built;
- each mma starts from 0, and its 16 products' sum is added into the accumulator with an
  ordinary float32 add. The tensor cores round each sum toward zero, so an mma that adds into
  the accumulator itself drifts on a long K whose partial sums grow much larger than the output
  (operands of mean 1 whose products cancel): 5.4 units of the error rule on a 1695-long K on the
  card, against torch's 0.24. A second accumulator of the warp's whole tile, added every 128 of
  K, fixed that but doubled the registers and halved the speed; one mma's result is 4 registers.

When M or N is 1 (a matrix times a vector), a tile would leave most of each mma idle and the
op is bound by reading the matrix. That case runs on the reduction builder as a dot product
along K, and the epilogue, if any, as an elementwise pass over the float32 result.
"""

import math
import pathlib
from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32
from cutlass.cute.nvgpu import cpasync, warp
from cutlass.cute.runtime import make_ptr

from sol_kernels.elementwise import CUTE_DTYPES as ELEMENTWISE_DTYPES
from sol_kernels.elementwise import elementwise_builder
from sol_kernels.reduction import reduction_builder
from sol_kernels.reduction_ops import ReductionOp, first
from sol_kernels.tuner import Param, Tuner

CUTE_DTYPES = {torch.bfloat16: cutlass.BFloat16, torch.float16: cutlass.Float16}


@dataclass(frozen=True)
class Tile:
    m: int
    n: int
    k: int
    stages: int
    warps_m: int  # warps along M and N; each warp computes (m / warps_m) x (n / warps_n)
    warps_n: int


# Without a tuned row for this GPU: 128 x 128 x 32 with 8 warps, as the sm120 dense GEMM example
# has its warps: 64 accumulators per thread, and 64 KiB of shared memory for 4 stages, which the
# float32 epilogue reuses. When M or N is at most 64, a 128-wide tile would mostly compute
# padding: 64 x 64 x 64 with 4 warps.
LARGE = Tile(128, 128, 32, 4, 4, 2)
SMALL = Tile(64, 64, 64, 3, 2, 2)
SMEM_BYTES = 99 * 1024  # sm120's shared memory per CTA


def default_tile(m: int, n: int) -> Tile:
    return SMALL if min(m, n) <= 64 else LARGE


def tile_fits(tile: Tile) -> bool:
    """Whether the kernel can run this tile for every vector width: its warps tile it in 16 x 16
    blocks, its copies cover it in whole rounds of threads, its stages and the float32 epilogue
    fit in shared memory, and each thread holds at most 64 accumulators."""
    m, n, k, threads = tile.m, tile.n, tile.k, 32 * tile.warps_m * tile.warps_n
    if threads not in (128, 256) or m % (16 * tile.warps_m) or n % (16 * tile.warps_n) or m * n > 64 * threads:
        return False
    if max((m + n) * k * tile.stages * 2, 4 * m * (n + 8)) > SMEM_BYTES:
        return False
    for vec in (1, 8):
        for rows in (m, n):
            for along in (k // vec, rows // vec):
                if along > threads or threads % along or rows * k // vec % threads:
                    return False
    return True


def vector_width(t: torch.Tensor, contiguous_dim: int) -> int:
    """The widest vector, in elements, that every row of t along contiguous_dim can be cut into
    from its start with no vector crossing the end of the row or an unaligned address."""
    vec = 8
    sizes_and_strides = [t.shape[contiguous_dim]] + [s for d, s in enumerate(t.stride()) if d != contiguous_dim]
    while vec > 1 and (t.data_ptr() // t.element_size() % vec or any(x % vec for x in sizes_and_strides)):
        vec //= 2
    return vec


@lru_cache(maxsize=None)
def compile_kernel(dtype: torch.dtype, a_k_major: bool, b_k_major: bool, vec_a: int, vec_b: int, vec_c: int,
                   tile: Tile, epilogue: Callable | None, extra_dtypes: tuple, extra_zeros: tuple):
    """The kernel for one variant. A is (M, K, L), B is (N, K, L) and the output (M, N, L), CuTe's
    order; a_k_major says A has stride 1 along K (else along M), b_k_major the same for B (else
    along N). Shapes, strides and addresses are run-time values, except that extra_zeros says
    which of each extra's strides along (M, N, L) are 0, which the kernel then knows."""
    elem = CUTE_DTYPES[dtype]
    threads = 32 * tile.warps_m * tile.warps_n
    bM, bN, bK = tile.m, tile.n, tile.k
    extra_types = [ELEMENTWISE_DTYPES[d] for d in extra_dtypes]
    k_vec = max(vec_a if a_k_major else 1, vec_b if b_k_major else 1)

    def smem_layout(k_major: bool, rows: int):
        """(rows, bK, stages) in 8-row atoms of 64 elements, swizzled on 16-byte chunks so that
        ldmatrix reads it without bank conflicts. A copy of up to 8 elements stays in one chunk."""
        major = min(bK if k_major else rows, 64)
        swizzle = cute.make_swizzle(min(major // 8, 8).bit_length() - 1, 4, 3)
        atom = (cute.make_layout((8, major), stride=(major, 1)) if k_major
                else cute.make_layout((major, 8), stride=(1, major)))
        return cute.tile_to_shape(atom, (rows, bK, tile.stages), (0, 1, 2)), swizzle

    def gmem_copy(k_major: bool, rows: int, vec: int):
        """Global to shared memory, vec elements per copy along the contiguous dim."""
        if vec == 1:  # cp.async moves 4, 8 or 16 bytes
            op = cute.nvgpu.CopyUniversalOp()
        else:  # .cg (L2 only) takes 16 bytes alone
            op = cpasync.CopyG2SOp(cache_mode=cpasync.LoadCacheMode.GLOBAL if vec == 8 else cpasync.LoadCacheMode.ALWAYS)
        atom = cute.make_copy_atom(op, elem, num_bits_per_copy=16 * vec)
        if k_major:
            along = bK // vec
            return cute.make_tiled_copy_tv(atom, cute.make_layout((threads // along, along), stride=(along, 1)),
                                           cute.make_layout((1, vec)))
        along = rows // vec
        return cute.make_tiled_copy_tv(atom, cute.make_layout((along, threads // along), stride=(1, along)),
                                       cute.make_layout((vec, 1)))

    @cute.jit
    def predicates(copy_src, coords, limit):
        """Per copy along the rows (M or N) of a tile, whether its first element is inside."""
        p = cute.make_rmem_tensor(
            cute.make_layout((copy_src.shape[0][1], cute.size(copy_src, mode=[1]), cute.size(copy_src, mode=[2])),
                             stride=(cute.size(copy_src, mode=[1]), 1, 0)), cutlass.Boolean)
        for v in range(p.shape[0]):
            for m in range(p.shape[1]):
                p[v, m, 0] = cute.elem_less(coords[(0, v), m, 0, 0][0], limit)
        return p

    @cute.kernel
    def kernel(mA: cute.Tensor, mB: cute.Tensor, mC: cute.Tensor, extras: tuple,
               sA_layout: cute.Layout, sA_swizzle: cute.Swizzle, sB_layout: cute.Layout, sB_swizzle: cute.Swizzle,
               copy_A: cute.TiledCopy, copy_B: cute.TiledCopy, copy_C: cute.TiledCopy, tiled_mma: cute.TiledMma,
               raster: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, bidy, batch = cute.arch.block_idx()
        M, N, K = mA.shape[0], mB.shape[0], mA.shape[1]
        tiles_m, tiles_n = cute.ceil_div(M, bM), cute.ceil_div(N, bN)
        # consecutive CTAs walk `raster` tiles along N before the next along M, so that they
        # share the tiles of A and B in L2
        tile_m, tile_n = bidx // raster, bidx % raster + bidy * raster
        if (tile_m < tiles_m) & (tile_n < tiles_n):
            coord = (tile_m, tile_n, None)
            gA = cute.local_tile(mA[None, None, batch], tiler=(bM, bN, bK), coord=coord, proj=(1, None, 1))
            gB = cute.local_tile(mB[None, None, batch], tiler=(bM, bN, bK), coord=coord, proj=(None, 1, 1))
            gC = cute.local_tile(mC[None, None, batch], tiler=(bM, bN, bK), coord=coord, proj=(1, 1, None))
            cA = cute.local_tile(cute.make_identity_tensor(mA.layout.shape)[None, None, batch], tiler=(bM, bN, bK),
                                 coord=coord, proj=(1, None, 1))
            cB = cute.local_tile(cute.make_identity_tensor(mB.layout.shape)[None, None, batch], tiler=(bM, bN, bK),
                                 coord=coord, proj=(None, 1, 1))
            # As in the example, the K tiles start below 0 by K's remainder, so that the first
            # tile is the partial one and the main loop needs no check along K. Every copy
            # along K lies wholly at k >= 0 or wholly below, since vec divides K.
            residual_k = cute.assume(K - Int32(bK) * cute.size(gA, mode=[2]), divby=k_vec)
            gA = cute.domain_offset((0, residual_k, 0), gA)
            gB = cute.domain_offset((0, residual_k, 0), gB)
            cA = cute.domain_offset((0, residual_k, 0), cA)
            cB = cute.domain_offset((0, residual_k, 0), cB)

            @cute.struct
            class SharedAB:
                a: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sA_layout)], 16]
                b: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sB_layout)], 16]

            # the float32 accumulators reuse A's and B's shared memory; rows padded by 8 so the
            # mma's 8 rows per write fall on 2 groups of banks
            sC_layout = cute.make_layout((bM, bN), stride=(bN + 8, 1))
            smem = cutlass.utils.SmemAllocator()
            storage = smem.allocate(max(SharedAB.size_in_bytes(), 4 * cute.cosize(sC_layout)), byte_alignment=16)
            sA = SharedAB(storage).a.get_tensor(sA_layout, swizzle=sA_swizzle)
            sB = SharedAB(storage).b.get_tensor(sB_layout, swizzle=sB_swizzle)

            thr_A, thr_B = copy_A.get_slice(tidx), copy_B.get_slice(tidx)
            tAgA, tAsA, tAcA = thr_A.partition_S(gA), thr_A.partition_D(sA), thr_A.partition_S(cA)
            tBgB, tBsB, tBcB = thr_B.partition_S(gB), thr_B.partition_D(sB), thr_B.partition_S(cB)
            tApA = predicates(tAgA, tAcA, M)
            tBpB = predicates(tBgB, tBcB, N)

            # rows past M or N are never loaded and stay 0, as does the first tile's part below k = 0
            tAsA.fill(0)
            tBsB.fill(0)
            cute.arch.sync_threads()
            stages = cute.size(tAsA, mode=[3])
            k_tiles = cute.size(tAgA, mode=[3])
            k_tile_next = Int32(0)
            for k in range(tApA.shape[2]):
                if cute.elem_less(Int32(-1), tAcA[0, 0, k, 0][1]):
                    cute.copy(copy_A, tAgA[None, None, k, 0], tAsA[None, None, k, 0], pred=tApA[None, None, k])
            for k in range(tBpB.shape[2]):
                if cute.elem_less(Int32(-1), tBcB[0, 0, k, 0][1]):
                    cute.copy(copy_B, tBgB[None, None, k, 0], tBsB[None, None, k, 0], pred=tBpB[None, None, k])
            k_tile_next = k_tile_next + 1
            cute.arch.cp_async_commit_group()
            for stage in range(1, stages - 1):
                if stage == k_tiles:
                    tApA.fill(0)
                    tBpB.fill(0)
                cute.copy(copy_A, tAgA[None, None, None, k_tile_next], tAsA[None, None, None, stage], pred=tApA)
                cute.copy(copy_B, tBgB[None, None, None, k_tile_next], tBsB[None, None, None, stage], pred=tBpB)
                k_tile_next = k_tile_next + 1
                cute.arch.cp_async_commit_group()

            thr_mma = tiled_mma.get_slice(tidx)
            tCsA, tCsB = thr_mma.partition_A(sA), thr_mma.partition_B(sB)
            tCrA = tiled_mma.make_fragment_A(tCsA[None, None, None, 0])
            tCrB = tiled_mma.make_fragment_B(tCsB[None, None, None, 0])
            acc = cute.make_rmem_tensor(thr_mma.partition_shape_C((bM, bN)), Float32)
            acc.fill(0.0)
            # one mma's result, added into acc with float32's rounding (see the module doc)
            one = cute.make_layout(1)
            part = cute.make_rmem_tensor(cute.append(cute.append(acc[None, 0, 0].layout, one), one), Float32)
            mma_v, mma_m, mma_n = cute.size(acc, mode=[0]), cute.size(acc, mode=[1]), cute.size(acc, mode=[2])

            # shared memory to registers with ldmatrix, transposed for an operand that is not K-major
            ldmatrix_A = cute.make_tiled_copy_A(
                cute.make_copy_atom(warp.LdMatrix8x8x16bOp(not a_k_major, 4), elem), tiled_mma)
            ldmatrix_B = cute.make_tiled_copy_B(
                cute.make_copy_atom(warp.LdMatrix8x8x16bOp(not b_k_major, 4), elem), tiled_mma)
            thr_ldA, thr_ldB = ldmatrix_A.get_slice(tidx), ldmatrix_B.get_slice(tidx)
            tCsA_view, tCrA_view = thr_ldA.partition_S(sA), thr_ldA.retile(tCrA)
            tCsB_view, tCrB_view = thr_ldB.partition_S(sB), thr_ldB.retile(tCrB)

            # The example's main loop: while the mma works on k-block i of one stage, ldmatrix
            # loads k-block i + 1, and cp.async fills the stage `stages - 1` tiles ahead.
            read_stage, write_stage = 0, stages - 1
            tCsA_p = tCsA_view[None, None, None, read_stage]
            tCsB_p = tCsB_view[None, None, None, read_stage]
            k_blocks = cute.size(tCrA, mode=[2])
            if k_blocks > 1:
                cute.arch.cp_async_wait_group(stages - 2)
                cute.arch.sync_threads()
                cute.copy(ldmatrix_A, tCsA_p[None, None, 0], tCrA_view[None, None, 0])
                cute.copy(ldmatrix_B, tCsB_p[None, None, 0], tCrB_view[None, None, 0])
            for k_tile in range(k_tiles):
                for k_block in cutlass.range(k_blocks, unroll_full=True):
                    if k_block == k_blocks - 1:
                        tCsA_p = tCsA_view[None, None, None, read_stage]
                        tCsB_p = tCsB_view[None, None, None, read_stage]
                        cute.arch.cp_async_wait_group(stages - 2)
                        cute.arch.sync_threads()
                    k_block_next = (k_block + 1) % k_blocks
                    cute.copy(ldmatrix_A, tCsA_p[None, None, k_block_next], tCrA_view[None, None, k_block_next])
                    cute.copy(ldmatrix_B, tCsB_p[None, None, k_block_next], tCrB_view[None, None, k_block_next])
                    if k_block == 0:
                        if k_tile + stages - 1 < k_tiles:
                            cute.copy(copy_A, tAgA[None, None, None, k_tile_next], tAsA[None, None, None, write_stage],
                                      pred=tApA)
                            cute.copy(copy_B, tBgB[None, None, None, k_tile_next], tBsB[None, None, None, write_stage],
                                      pred=tBpB)
                        k_tile_next = k_tile_next + 1
                        cute.arch.cp_async_commit_group()
                        write_stage = read_stage
                        read_stage = read_stage + 1
                        if read_stage == stages:
                            read_stage = 0
                    for mi in cutlass.range_constexpr(mma_m):
                        for ni in cutlass.range_constexpr(mma_n):
                            a_frag, b_frag = tCrA[None, mi, k_block], tCrB[None, ni, k_block]
                            part.fill(0.0)
                            cute.gemm(tiled_mma, part, cute.make_tensor(a_frag.iterator, cute.append(a_frag.layout, one)),
                                      cute.make_tensor(b_frag.iterator, cute.append(b_frag.layout, one)), part)
                            for v in cutlass.range_constexpr(mma_v):
                                acc[v, mi, ni] = acc[v, mi, ni] + part[v, 0, 0]

            cute.arch.cp_async_wait_group(0)
            cute.arch.sync_threads()

            # Epilogue: the float32 accumulators to shared memory, then each thread takes vec_c
            # neighbouring outputs of one row, applies the epilogue there and stores one vector.
            sC = cute.make_tensor(cute.recast_ptr(sA.iterator, dtype=Float32), sC_layout)
            cute.autovec_copy(acc, thr_mma.partition_C(sC))
            cute.arch.sync_threads()
            thr_C = copy_C.get_slice(tidx)
            tDsC, tDgC = thr_C.partition_S(sC), thr_C.partition_D(gC)
            tDcC = thr_C.partition_D(cute.local_tile(cute.make_identity_tensor((M, N)), tiler=(bM, bN, bK),
                                                     coord=coord, proj=(1, 1, None)))
            rAcc = cute.make_fragment_like(tDsC, Float32)
            cute.autovec_copy(tDsC, rAcc)
            rOut = cute.make_fragment_like(tDgC, elem)
            for i in cutlass.range_constexpr(cute.size(rAcc)):
                y = rAcc[i]
                if cutlass.const_expr(epilogue is not None):
                    m, n = tDcC[i]
                    xs = []
                    # Past the edges, where nothing is stored, an extra is read at the edge, so that the
                    # read needs no branch: then a bias's rows, all at one address, load once.
                    m_in, n_in = cutlass.select_(m < M, m, M - 1), cutlass.select_(n < N, n, N - 1)
                    for j in cutlass.range_constexpr(len(extra_types)):
                        xs.append(extras[j][m_in, n_in, batch].to(Float32))
                    y = epilogue(y, *xs)
                rOut[i] = y.to(elem)
            # each copy holds vec_c outputs of one row, all inside or all outside, as vec_c divides N
            for v in cutlass.range_constexpr(cute.size(tDgC, mode=[1])):
                for w in cutlass.range_constexpr(cute.size(tDgC, mode=[2])):
                    m, n = tDcC[0, v, w]
                    if (m < M) & (n < N):
                        cute.copy(copy_C, rOut[None, v, w], tDgC[None, v, w])

    @cute.jit
    def launcher(pA: cute.Pointer, pB: cute.Pointer, pC: cute.Pointer, pExtras: tuple,
                 M: Int32, N: Int32, K: Int32, L: Int32, a_strides: tuple, b_strides: tuple, c_strides: tuple,
                 extra_strides: tuple, raster: Int32, stream: cuda.CUstream):
        # The stride 1 is static, so CuTe can vectorize along it; the others, and K where an
        # operand is contiguous along it, are promised to be multiples of the vector width,
        # which the builder checked.
        K = cute.assume(K, divby=k_vec)
        a_row, a_batch = cute.assume(a_strides[0], divby=vec_a), cute.assume(a_strides[1], divby=vec_a)
        b_row, b_batch = cute.assume(b_strides[0], divby=vec_b), cute.assume(b_strides[1], divby=vec_b)
        mA = cute.make_tensor(pA, cute.make_layout((M, K, L), stride=(a_row, 1, a_batch) if a_k_major
                                                   else (1, a_row, a_batch)))
        mB = cute.make_tensor(pB, cute.make_layout((N, K, L), stride=(b_row, 1, b_batch) if b_k_major
                                                   else (1, b_row, b_batch)))
        mC = cute.make_tensor(pC, cute.make_layout(
            (M, N, L), stride=(cute.assume(c_strides[0], divby=vec_c), 1, cute.assume(c_strides[1], divby=vec_c))))
        extras = tuple(cute.make_tensor(p, cute.make_layout((M, N, L), stride=tuple(0 if z else x for z, x in zip(zs, s))))
                       for p, s, zs in zip(pExtras, extra_strides, extra_zeros))

        sA_layout, sA_swizzle = smem_layout(a_k_major, bM)
        sB_layout, sB_swizzle = smem_layout(b_k_major, bN)
        copy_A, copy_B = gmem_copy(a_k_major, bM, vec_a), gmem_copy(b_k_major, bN, vec_b)
        along = bN // vec_c
        copy_C = cute.make_tiled_copy_tv(
            cute.make_copy_atom(cute.nvgpu.CopyUniversalOp(), elem, num_bits_per_copy=16 * vec_c),
            cute.make_layout((threads // along, along), stride=(along, 1)), cute.make_layout((1, vec_c)))
        # 16 x 16 per warp per mma, so that ldmatrix loads 4 matrices at once
        tiled_mma = cute.make_tiled_mma(warp.MmaF16BF16Op(elem, Float32, (16, 8, 16)),
                                        cute.make_layout((tile.warps_m, tile.warps_n, 1)),
                                        permutation_mnk=(tile.warps_m * 16, tile.warps_n * 16, 16))
        tiles_m, tiles_n = cute.ceil_div(M, bM), cute.ceil_div(N, bN)
        kernel(mA, mB, mC, extras, sA_layout, sA_swizzle, sB_layout, sB_swizzle, copy_A, copy_B, copy_C, tiled_mma,
               raster).launch(grid=(tiles_m * raster, cute.ceil_div(tiles_n, raster), L), block=(threads, 1, 1),
                              stream=stream)

    # any address will do; the alignment each pointer promises is checked by the wrapper
    def ptr(t, align):
        return make_ptr(t, 4096, cute.AddressSpace.gmem, assumed_align=align)

    one = Int32(1)
    return cute.compile(launcher, ptr(elem, 2 * vec_a), ptr(elem, 2 * vec_b), ptr(elem, 2 * vec_c),
                        tuple(ptr(t, t.width // 8) for t in extra_types), one, one, one, one, (one, one), (one, one),
                        (one, one), tuple((one, one, one) for _ in extra_types), one, cuda.CUstream(0))


def raster_factor(tiles_n: int) -> int:
    """How many tiles along N consecutive CTAs walk, the example's thresholds."""
    return 8 if tiles_n > 5 else 4 if tiles_n > 2 else 2 if tiles_n > 1 else 1


DOT = ReductionOp("dot", (Float32,), lambda: (Float32(0.0),), lambda s, xs, i: (s[0] + xs[0] * xs[1],),
                  lambda a, b: (a[0] + b[0],), first, torch_call=lambda a, b: (a * b).sum(-1), reduce_inputs=2)


def gemv_builder(a: torch.Tensor, b: torch.Tensor, *extras: torch.Tensor, out_like: torch.Tensor,
                 epilogue: Callable | None) -> Callable:
    """M or N is 1: each output is a dot product along K, reduced by the reduction builder with
    the matrix as its first input, so that it walks the matrix along its stride-1 dim."""
    L, M, K = a.shape
    N = b.shape[2]
    if N == 1:  # A (L, M, K) times a column; B's column broadcasts along M
        big, vector, out_dim = a, b.transpose(1, 2).expand(L, M, K), 2
    else:  # a row times B; the row broadcasts along N
        big, vector, out_dim = b.transpose(1, 2), a.expand(L, N, K), 1
    rows_like = out_like.select(out_dim, 0)  # (L, M) or (L, N)
    acc_like = rows_like if epilogue is None else torch.empty(rows_like.shape, dtype=torch.float32, device=a.device)
    dot = reduction_builder(DOT, big, vector, dims=(2,), outs_like=(acc_like,))
    finish = None
    if epilogue is not None:
        finish = elementwise_builder(epilogue, acc_like.unsqueeze(out_dim), *extras, out_like=out_like,
                                     common_dtype=torch.float32)

    def kernel_wrapper(a, b, *extras, out):
        if N == 1:
            big, vector = a, b.transpose(1, 2).expand(L, M, K)
        else:
            big, vector = b.transpose(1, 2), a.expand(L, N, K)
        if finish is None:
            dot(big, vector, out=(out.select(out_dim, 0),))
        else:
            dot(big, vector, out=(acc_like,))
            finish(acc_like.unsqueeze(out_dim), *extras, out=out)
        return out

    return kernel_wrapper


def operand_layout(a: torch.Tensor, b: torch.Tensor) -> tuple[bool, bool, int, int]:
    """(a_k_major, b_k_major, vec_a, vec_b) for a (L, M, K) and b (L, K, N): whether each is
    contiguous along K, and the vector width each loads with."""
    K = a.shape[2]
    a_k_major = a.stride(2) == 1 and K > 1 or a.stride(1) != 1
    b_k_major = b.stride(1) == 1 and K > 1 or b.stride(2) != 1
    assert a.stride(2 if a_k_major else 1) == 1 and b.stride(1 if b_k_major else 2) == 1, "one dim of stride 1"
    return a_k_major, b_k_major, vector_width(a, 2 if a_k_major else 1), vector_width(b, 1 if b_k_major else 2)


def gemm_builder(a: torch.Tensor, b: torch.Tensor, *extras: torch.Tensor, out_like: torch.Tensor,
                 epilogue: Callable | None = None, tile: Tile | None = None) -> Callable:
    """The kernel for out = epilogue(a @ b, *extras), batched over the first dim. a is (L, M, K)
    and b (L, K, N), each with stride 1 along one of its last two dims (any stride, 0 included,
    along L); every extra broadcasts to (L, M, N); out_like (a meta tensor is fine) gives the
    output's dtype and strides, with stride 1 along N. epilogue(acc, *extras) takes and returns
    Float32 values, or is None for the plain product. tile overrides the tuned table's tile.
    Returns fn(a, b, *extras, out=)."""
    assert a.dtype in CUTE_DTYPES and a.dtype == b.dtype == out_like.dtype
    L, M, K = a.shape
    N = b.shape[2]
    assert b.shape == (L, K, N) and out_like.shape == (L, M, N) and M > 0 and N > 0 and K > 0
    assert epilogue is not None or not extras
    if M == 1 or N == 1:
        return gemv_builder(a, b, *extras, out_like=out_like, epilogue=epilogue)

    for t in (a, b) + extras:  # the kernel indexes with 32-bit integers
        assert sum((n - 1) * abs(s) for n, s in zip(t.shape, t.stride())) < 2**31
    # out's offset within a batch is a 32-bit product; the step between batches is 64-bit
    assert (M - 1) * abs(out_like.stride(1)) + (N - 1) * abs(out_like.stride(2)) < 2**31, \
        "out's offsets within one batch must fit in 32 bits"
    a_k_major, b_k_major, vec_a, vec_b = operand_layout(a, b)
    assert out_like.stride(2) == 1 or N == 1
    tile = tuned_tile(a, b) if tile is None else tile
    assert tile_fits(tile), tile
    # the CuTe views: A (M, K, L), B (N, K, L), out (M, N, L)
    a_strides = (a.stride(1) if a_k_major else a.stride(2), a.stride(0))
    b_strides = (b.stride(2) if b_k_major else b.stride(1), b.stride(0))
    c_strides = (out_like.stride(1), out_like.stride(0))
    views = [x.broadcast_to(L, M, N) for x in extras]
    extra_strides = tuple((v.stride(1), v.stride(2), v.stride(0)) for v in views)
    vec_c = 8
    while vec_c > 1 and (N % vec_c or c_strides[0] % vec_c or c_strides[1] % vec_c):
        vec_c //= 2
    compiled = compile_kernel(a.dtype, a_k_major, b_k_major, vec_a, vec_b, vec_c, tile, epilogue,
                              tuple(x.dtype for x in extras), tuple(tuple(s == 0 for s in t) for t in extra_strides))
    raster = raster_factor(-(-N // tile.n))
    elem = CUTE_DTYPES[a.dtype]
    extra_types = [ELEMENTWISE_DTYPES[x.dtype] for x in extras]
    layouts = (a.stride(), b.stride(), [v.stride() for v in views], out_like.stride())

    def kernel_wrapper(a, b, *extras, out):
        # The kernel takes these strides and alignments and does not check them against the tensors.
        views = [x.broadcast_to(L, M, N) for x in extras]
        assert (a.stride(), b.stride(), [v.stride() for v in views], out.stride()) == layouts
        assert a.shape == (L, M, K) and b.shape == (L, K, N) and out.shape == (L, M, N)
        for t, vec in ((a, vec_a), (b, vec_b), (out, vec_c)):
            assert t.data_ptr() % (2 * vec) == 0
        p_extras = tuple(make_ptr(e, v.data_ptr(), cute.AddressSpace.gmem, assumed_align=v.element_size())
                         for v, e in zip(views, extra_types))
        compiled(make_ptr(elem, a.data_ptr(), cute.AddressSpace.gmem, assumed_align=2 * vec_a),
                 make_ptr(elem, b.data_ptr(), cute.AddressSpace.gmem, assumed_align=2 * vec_b),
                 make_ptr(elem, out.data_ptr(), cute.AddressSpace.gmem, assumed_align=2 * vec_c),
                 p_extras, M, N, K, L, a_strides, b_strides, c_strides, extra_strides, raster,
                 cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return kernel_wrapper


# The tuned table. Its keys are M, N and K rounded to the nearest power of 2 (as log2) and whether
# both operands load 8 elements at a time; tools/tune_gemm.py times every tile that fits on one
# shape per key, on the card, and writes the fastest. The eval only reads it.
TILE_PARAMS = {"tile_m": Param((64, 128, 256)), "tile_n": Param((64, 128, 256)), "tile_k": Param((32, 64)),
               "stages": Param((3, 4, 5)), "warps_m": Param((2, 4)), "warps_n": Param((2, 4))}
TILES_CSV = pathlib.Path(__file__).with_name("gemm_tiles.csv")


def tile_keys(a: torch.Tensor, b: torch.Tensor) -> dict:
    _, M, K = a.shape
    _, _, vec_a, vec_b = operand_layout(a, b)
    return {"log2_m": round(math.log2(M)), "log2_n": round(math.log2(b.shape[2])), "log2_k": round(math.log2(K)),
            "wide": int(min(vec_a, vec_b) == 8)}


def as_tile(config: dict) -> Tile:
    return Tile(config["tile_m"], config["tile_n"], config["tile_k"], config["stages"], config["warps_m"],
                config["warps_n"])


def nearest_row(a: torch.Tensor, b: torch.Tensor) -> dict:
    """For keys the table lacks: the row of this GPU nearest in log2 M, N and K, among rows with
    the same `wide` if there are any; with no row for this GPU, the untuned default."""
    arch, *keys = TILE_TUNER._prep_keys(a, b)
    rows = [(k, c) for k, c in TILE_TUNER.configs.items() if k[0] == arch]
    if not rows:
        t = default_tile(a.shape[1], b.shape[2])
        return {"tile_m": t.m, "tile_n": t.n, "tile_k": t.k, "stages": t.stages, "warps_m": t.warps_m,
                "warps_n": t.warps_n}
    names = TILE_TUNER.keys[1:]
    want = dict(zip(names, keys, strict=True))
    def distance(row):
        got = dict(zip(names, row[0][1:], strict=True))
        return (got["wide"] != want["wide"], sum(abs(got[n] - want[n]) for n in ("log2_m", "log2_n", "log2_k")), row[0])
    return min(rows, key=distance)[1]


def timed_gemm(a, b, out, *, tile_m, tile_n, tile_k, stages, warps_m, warps_n):
    """out = a @ b with one tile, for the tuner to time."""
    tile = Tile(tile_m, tile_n, tile_k, stages, warps_m, warps_n)
    return gemm_builder(a, b, out_like=out, tile=tile)(a, b, out=out)


TILE_TUNER = Tuner(timed_gemm, TILES_CSV, TILE_PARAMS, tile_keys, autotune=False,
                   prune=lambda config: tile_fits(as_tile(config)), fallback=nearest_row)


def tuned_tile(a: torch.Tensor, b: torch.Tensor) -> Tile:
    return as_tile(TILE_TUNER.lookup(a, b))
