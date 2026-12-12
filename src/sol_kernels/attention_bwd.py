"""Attention backward: the gradients of q, k and v for the attention forward in
sol_kernels.attention_fwd, from its output O, the output's gradient dO and the log-sum-exp
the forward saved. A flash-attention-2 backward: P is recomputed from the log-sum-exp, block by
block, and no attention matrix is stored.

With S = scale Q K^T and P = softmax(S) row by row,
    dV = P^T dO,  dP = dO V^T,  dS = P (dP - D),  dQ = scale dS K,  dK = scale dS^T Q,
where D_i = sum_j P_ij dP_ij = sum_d dO_id O_id, one value per query row.

Three steps:
- D from dO and O, as a reduction over the head dim on sol_kernels.reduction;
- the main kernel. Each CTA takes one block of keys of one key-value head and keeps K, V, dK
  and dV for it. It walks the query heads that share that key-value head and, for each, the
  blocks of query rows: S and dP on the tensor cores in float32, P and dS rounded to the input
  dtype in shared memory, then dV += P^T dO and dK += dS^T Q in registers, and dQ = dS K added
  to a float32 buffer with atomic adds, since many CTAs write the same rows of dQ. Summing a
  key-value head's query heads inside the CTA gives grouped-query attention its dK and dV with
  no atomics;
- dQ = scale times that buffer, rounded to the input dtype, on sol_kernels.elementwise.

The mma, shared memory and copy setup follow attention_fwd and flash-attention's
FlashAttentionBackwardSm80 (flash_attn/cute/flash_bwd.py), on the same warp-level mma.sync
that sm120's tensor cores take.
"""

import math
from collections.abc import Callable
from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32
from cutlass.cute.nvgpu import cpasync, warp
from cutlass.cute.runtime import make_ptr

from sol_kernels.elementwise import elementwise_builder
from sol_kernels.reduction import reduction_builder
from sol_kernels.reduction_ops import ReductionOp

CUTE_DTYPES = {torch.bfloat16: cutlass.BFloat16, torch.float16: cutlass.Float16}
THREADS = 256  # 8 warps, laid out over each mma tile as set at its tiled_mma
M_BLOCK = 64   # query rows per step
N_BLOCK = 64   # keys per CTA
LOG2_E = math.log2(math.e)

# D_i = sum_d dO_id O_id, accumulated in float32
DOT = ReductionOp("dot", (Float32,), lambda: (Float32(0.0),), lambda s, xs, i: (s[0] + xs[0] * xs[1],),
                  lambda a, b: (a[0] + b[0],), lambda s, n, p: (s[0],), None, reduce_inputs=2)


def scaled(a, s):
    return a * s


def mn_view(acc: cute.Tensor) -> cute.Tensor:
    """An accumulator fragment ((2, 2), MMA_M, MMA_N) viewed as (rows, columns) of this thread."""
    col_major = cute.make_layout(acc.layout.shape)
    mn = cute.make_layout(
        ((col_major.shape[0][1], col_major.shape[1]), (col_major.shape[0][0], col_major.shape[2])),
        stride=((col_major.stride[0][1], col_major.stride[1]), (col_major.stride[0][0], col_major.stride[2])),
    )
    return cute.make_tensor(acc.iterator, cute.composition(acc.layout, mn))


def transposed(s: cute.Tensor, rows: int, cols: int) -> cute.Tensor:
    """A (rows, cols) smem tile viewed as (cols, rows)."""
    return cute.composition(s, cute.make_layout((cols, rows), stride=(rows, 1)))


@cute.jit
def gemm(tiled_mma, acc, rA, rB, sA, sB, copy_A, copy_B):
    """acc += A B^T over the k-slices of A and B in smem, loading the next slice while the mma runs."""
    rA_view, rB_view = copy_A.retile(rA), copy_B.retile(rB)
    cute.copy(copy_A, sA[None, None, 0], rA_view[None, None, 0])
    cute.copy(copy_B, sB[None, None, 0], rB_view[None, None, 0])
    n_k = cute.size(sA.shape[2])
    for k in cutlass.range_constexpr(n_k):
        if cutlass.const_expr(k + 1 < n_k):
            cute.copy(copy_A, sA[None, None, k + 1], rA_view[None, None, k + 1])
            cute.copy(copy_B, sB[None, None, k + 1], rB_view[None, None, k + 1])
        cute.gemm(tiled_mma, acc, rA[None, None, k], rB[None, None, k], acc)


@lru_cache(maxsize=None)
def compile_kernel(dtype: torch.dtype, head_dim: int, causal: bool):
    """The main kernel for one dtype, head dim and causal flag. Shapes and the scale are
    passed at run time."""
    elem = CUTE_DTYPES[dtype]
    D = head_dim

    @cute.jit
    def load_rows(gmem_copy, tg, ts, tc, limit):
        """cp.async a tile's rows below limit; zero the rest."""
        for m in cutlass.range_constexpr(cute.size(ts.shape[1])):
            if tc[0, m, 0][0] < limit:
                cute.copy(gmem_copy, tg[None, m, None], ts[None, m, None])
            else:
                ts[None, m, None].fill(0)

    @cute.jit
    def load_block(gmem_copy, thr_copy, mX, sX, batch, head, m_block, Sq):
        """cp.async one block of M_BLOCK rows of Q or dO into smem, as a group of its own."""
        gX = cute.local_tile(mX[batch, head, None, None], (M_BLOCK, D), (m_block, 0))
        cX = cute.local_tile(cute.make_identity_tensor((Sq, D)), (M_BLOCK, D), (m_block, 0))
        load_rows(gmem_copy, thr_copy.partition_S(gX), thr_copy.partition_D(sX), thr_copy.partition_S(cX), Sq)
        cute.arch.cp_async_commit_group()

    @cute.jit
    def store_rows(tiled_mma, gmem_copy_out, acc, s, g, c, limit, tidx):
        """Round a (rows, D) accumulator to the input dtype and store its rows below limit,
        through smem so that the global stores are 128 bits wide."""
        r = cute.make_fragment_like(acc, elem)
        r.store(acc.load().to(elem))
        smem_copy = cute.make_tiled_copy_C(cute.make_copy_atom(cute.nvgpu.CopyUniversalOp(), elem), tiled_mma)
        thr = smem_copy.get_slice(tidx)
        cute.copy(smem_copy, thr.retile(r), thr.partition_D(s))
        cute.arch.sync_threads()
        thr_out = gmem_copy_out.get_slice(tidx)
        ts, tg, tc = thr_out.partition_S(s), thr_out.partition_D(g), thr_out.partition_D(c)
        rg = cute.make_fragment_like(tg, elem)
        cute.copy(gmem_copy_out, ts, rg)
        for m in cutlass.range_constexpr(cute.size(tg.shape[1])):
            if tc[0, m, 0][0] < limit:
                cute.copy(gmem_copy_out, rg[None, m, None], tg[None, m, None])

    @cute.kernel
    def kernel(mQ: cute.Tensor, mK: cute.Tensor, mV: cute.Tensor, mdO: cute.Tensor, mLSE: cute.Tensor,
               mD: cute.Tensor, mdQ: cute.Tensor, mdK: cute.Tensor, mdV: cute.Tensor, scale: Float32,
               scale_log2: Float32, sQ_layout: cute.ComposedLayout, sK_layout: cute.ComposedLayout,
               sP_layout: cute.ComposedLayout, gmem_copy: cute.TiledCopy, gmem_copy_out: cute.TiledCopy,
               mma_sdp: cute.TiledMma, mma_dkv: cute.TiledMma, mma_dq: cute.TiledMma,
               SharedStorage: cutlass.Constexpr):
        tidx, _, _ = cute.arch.thread_idx()
        n_block, kv_head, batch = cute.arch.block_idx()
        group = mQ.shape[1] // mK.shape[1]
        Sq, Sk = mQ.shape[2], mK.shape[2]

        # The query blocks that see these keys: with torch's causal mask query i sees keys
        # 0..i, so the first block is the one holding row n_block * N_BLOCK
        m_end = cute.ceil_div(Sq, M_BLOCK)
        m_start = 0
        if cutlass.const_expr(causal):
            m_start = cutlass.min(n_block * N_BLOCK // M_BLOCK, m_end)

        storage = cutlass.memory.SmemAllocator().allocate(SharedStorage)
        sQ = storage.sQ.get_tensor(sQ_layout)
        sdO = storage.sdO.get_tensor(sQ_layout)
        sK = storage.sK.get_tensor(sK_layout)
        sV = storage.sV.get_tensor(sK_layout)
        sP = storage.sP.get_tensor(sP_layout)
        sdS = storage.sdS.get_tensor(sP_layout)
        sQt, sdOt = transposed(sQ, M_BLOCK, D), transposed(sdO, M_BLOCK, D)
        sKt = transposed(sK, N_BLOCK, D)
        sPt, sdSt = transposed(sP, M_BLOCK, N_BLOCK), transposed(sdS, M_BLOCK, N_BLOCK)

        # K and V for this CTA, rows past Sk zeroed
        thr_copy = gmem_copy.get_slice(tidx)
        gK = cute.local_tile(mK[batch, kv_head, None, None], (N_BLOCK, D), (n_block, 0))
        gV = cute.local_tile(mV[batch, kv_head, None, None], (N_BLOCK, D), (n_block, 0))
        cKV = cute.local_tile(cute.make_identity_tensor((Sk, D)), (N_BLOCK, D), (n_block, 0))
        tKVcKV = thr_copy.partition_S(cKV)
        load_rows(gmem_copy, thr_copy.partition_S(gK), thr_copy.partition_D(sK), tKVcKV, Sk)
        load_rows(gmem_copy, thr_copy.partition_S(gV), thr_copy.partition_D(sV), tKVcKV, Sk)
        cute.arch.cp_async_commit_group()

        thr_sdp, thr_dkv, thr_dq = mma_sdp.get_slice(tidx), mma_dkv.get_slice(tidx), mma_dq.get_slice(tidx)
        acc_dK = cute.make_rmem_tensor(thr_dkv.partition_shape_C((N_BLOCK, D)), Float32)
        acc_dV = cute.make_rmem_tensor(thr_dkv.partition_shape_C((N_BLOCK, D)), Float32)
        acc_dK.fill(0.0)
        acc_dV.fill(0.0)

        # register fragments of the mma operands
        tSrQ = thr_sdp.make_fragment_A(thr_sdp.partition_A(sQ))
        tSrK = thr_sdp.make_fragment_B(thr_sdp.partition_B(sK))
        tdPrdO = thr_sdp.make_fragment_A(thr_sdp.partition_A(sdO))
        tdPrV = thr_sdp.make_fragment_B(thr_sdp.partition_B(sV))
        tdVrPt = thr_dkv.make_fragment_A(thr_dkv.partition_A(sPt))
        tdVrdOt = thr_dkv.make_fragment_B(thr_dkv.partition_B(sdOt))
        tdKrdSt = thr_dkv.make_fragment_A(thr_dkv.partition_A(sdSt))
        tdKrQt = thr_dkv.make_fragment_B(thr_dkv.partition_B(sQt))
        tdQrdS = thr_dq.make_fragment_A(thr_dq.partition_A(sdS))
        tdQrKt = thr_dq.make_fragment_B(thr_dq.partition_B(sKt))

        # smem to registers with ldmatrix; the transposed views are read with its transpose
        ldm = cute.make_copy_atom(warp.LdMatrix8x8x16bOp(transpose=False, num_matrices=4), elem)
        ldm_t = cute.make_copy_atom(warp.LdMatrix8x8x16bOp(transpose=True, num_matrices=4), elem)
        copy_sdp_A = cute.make_tiled_copy_A(ldm, mma_sdp).get_slice(tidx)
        copy_sdp_B = cute.make_tiled_copy_B(ldm, mma_sdp).get_slice(tidx)
        copy_dkv_A = cute.make_tiled_copy_A(ldm_t, mma_dkv).get_slice(tidx)
        copy_dkv_B = cute.make_tiled_copy_B(ldm_t, mma_dkv).get_slice(tidx)
        copy_dq_A = cute.make_tiled_copy_A(ldm, mma_dq).get_slice(tidx)
        copy_dq_B = cute.make_tiled_copy_B(ldm_t, mma_dq).get_slice(tidx)
        tSsQ, tdPsdO = copy_sdp_A.partition_S(sQ), copy_sdp_A.partition_S(sdO)
        tSsK, tdPsV = copy_sdp_B.partition_S(sK), copy_sdp_B.partition_S(sV)
        tdVsPt, tdKsdSt = copy_dkv_A.partition_S(sPt), copy_dkv_A.partition_S(sdSt)
        tdVsdOt, tdKsQt = copy_dkv_B.partition_S(sdOt), copy_dkv_B.partition_S(sQt)
        tdQsdS, tdQsKt = copy_dq_A.partition_S(sdS), copy_dq_B.partition_S(sKt)
        # P and dS from the accumulators to smem
        copy_PdS = cute.make_tiled_copy_C(
            cute.make_copy_atom(cute.nvgpu.CopyUniversalOp(), elem, num_bits_per_copy=2 * elem.width),
            mma_sdp).get_slice(tidx)
        tPsP, tdSsdS = copy_PdS.partition_D(sP), copy_PdS.partition_D(sdS)

        # The steps walk the query blocks of each query head that shares this key-value head.
        # A step's Q and dO are loaded during the step before: Q once the dK mma is done with
        # sQ, dO once the dV mma is done with sdO. With one CTA on each SM at head dim 128,
        # nothing else would hide the loads.
        n_m = m_end - m_start
        steps = group * n_m

        if steps > 0:
            load_block(gmem_copy, thr_copy, mQ, sQ, batch, kv_head * group, m_start, Sq)
            load_block(gmem_copy, thr_copy, mdO, sdO, batch, kv_head * group, m_start, Sq)
        for step in range(steps):
            head, m_block = kv_head * group + step // n_m, m_start + step % n_m
            # the next step's head and query block
            next_head, next_m = kv_head * group + (step + 1) // n_m, m_start + (step + 1) % n_m
            cute.arch.cp_async_wait_group(1)  # this step's Q; its dO may still be on the way
            cute.arch.sync_threads()

            # S = Q K^T and dP = dO V^T
            acc_S = cute.make_rmem_tensor(thr_sdp.partition_shape_C((M_BLOCK, N_BLOCK)), Float32)
            acc_dP = cute.make_rmem_tensor(thr_sdp.partition_shape_C((M_BLOCK, N_BLOCK)), Float32)
            acc_S.fill(0.0)
            acc_dP.fill(0.0)
            acc_S_mn, acc_dP_mn = mn_view(acc_S), mn_view(acc_dP)
            cS = cute.local_tile(cute.make_identity_tensor((m_end * M_BLOCK, Sk)), (M_BLOCK, N_BLOCK),
                                 (m_block, n_block))
            tScS_mn = mn_view(thr_sdp.partition_C(cS))
            # lse and D of this thread's rows, loaded before the mma so that it hides their latency.
            # A row past Sq gets lse = inf, so its P is 0.
            rows = cute.size(acc_S_mn.shape[0])
            lse_log2 = cute.make_rmem_tensor((rows,), Float32)
            row_d = cute.make_rmem_tensor((rows,), Float32)
            for r in cutlass.range_constexpr(rows):
                row = tScS_mn[r, 0][0]
                lse_log2[r] = Float32.inf
                row_d[r] = Float32(0.0)
                if row < Sq:
                    lse_log2[r] = mLSE[batch, head, row] * LOG2_E
                    row_d[r] = mD[batch, head, row]
            gemm(mma_sdp, acc_S, tSrQ, tSrK, tSsQ, tSsK, copy_sdp_A, copy_sdp_B)
            cute.arch.cp_async_wait_group(0)
            cute.arch.sync_threads()
            gemm(mma_sdp, acc_dP, tdPrdO, tdPrV, tdPsdO, tdPsV, copy_sdp_A, copy_sdp_B)

            # P = exp(scale S - lse), 0 where the mask hides the key or past Sk; dS = P (dP - D).
            # exp2 keeps subnormal results: a key that a causal mask shows to few, peaked rows
            # can have only subnormal P, and flushing them to 0 (fastmath's ex2.approx.ftz)
            # zeroes that key's dK.
            for r in cutlass.range_constexpr(rows):
                row = tScS_mn[r, 0][0]
                col_limit = Sk
                if cutlass.const_expr(causal):
                    col_limit = cutlass.min(row + 1, Sk)
                for c in cutlass.range_constexpr(cute.size(acc_S_mn.shape[1])):
                    p = cute.math.exp2(acc_S_mn[r, c] * scale_log2 - lse_log2[r], approx=True)
                    if tScS_mn[0, c][1] >= col_limit:
                        p = Float32(0.0)
                    acc_S_mn[r, c] = p
                    acc_dP_mn[r, c] = p * (acc_dP_mn[r, c] - row_d[r])
            rP = cute.make_fragment_like(acc_S, elem)
            rP.store(acc_S.load().to(elem))
            rdS = cute.make_fragment_like(acc_dP, elem)
            rdS.store(acc_dP.load().to(elem))
            cute.copy(copy_PdS, copy_PdS.retile(rP), tPsP)
            cute.copy(copy_PdS, copy_PdS.retile(rdS), tdSsdS)
            cute.arch.sync_threads()

            # dK += dS^T Q and dV += P^T dO, each followed by the next step's load into the
            # smem it is done with; then dQ += dS K into the float32 buffer
            gemm(mma_dkv, acc_dK, tdKrdSt, tdKrQt, tdKsdSt, tdKsQt, copy_dkv_A, copy_dkv_B)
            cute.arch.sync_threads()
            if step + 1 < steps:
                load_block(gmem_copy, thr_copy, mQ, sQ, batch, next_head, next_m, Sq)
            gemm(mma_dkv, acc_dV, tdVrPt, tdVrdOt, tdVsPt, tdVsdOt, copy_dkv_A, copy_dkv_B)
            cute.arch.sync_threads()
            if step + 1 < steps:
                load_block(gmem_copy, thr_copy, mdO, sdO, batch, next_head, next_m, Sq)
            acc_dQ = cute.make_rmem_tensor(thr_dq.partition_shape_C((M_BLOCK, D)), Float32)
            acc_dQ.fill(0.0)
            gemm(mma_dq, acc_dQ, tdQrdS, tdQrKt, tdQsdS, tdQsKt, copy_dq_A, copy_dq_B)
            gdQ = cute.local_tile(mdQ[batch, head, None, None], (M_BLOCK, D), (m_block, 0))
            cQ = cute.local_tile(cute.make_identity_tensor((Sq, D)), (M_BLOCK, D), (m_block, 0))
            tdQgdQ, tdQcdQ = thr_dq.partition_C(gdQ), thr_dq.partition_C(cQ)
            for i in cutlass.range_constexpr(cute.size(acc_dQ)):
                if tdQcdQ[i][0] < Sq:
                    cute.arch.red(tdQgdQ.iterator + cute.crd2idx(i, tdQgdQ.layout), acc_dQ[i],
                                  op="add", dtype=Float32, sem="relaxed", scope="gpu")
            # the next step writes sP and sdS only after its second barrier, which every warp
            # passes once done with them here

        # dK = scale dS^T Q; dK and dV through the smem of K and V, rows past Sk not stored
        acc_dK.store(acc_dK.load() * scale)
        gdK = cute.local_tile(mdK[batch, kv_head, None, None], (N_BLOCK, D), (n_block, 0))
        gdV = cute.local_tile(mdV[batch, kv_head, None, None], (N_BLOCK, D), (n_block, 0))
        cute.arch.cp_async_wait_group(0)  # K and V were never waited on if this CTA had no query block
        cute.arch.sync_threads()
        store_rows(mma_dkv, gmem_copy_out, acc_dK, sK, gdK, cKV, Sk, tidx)
        store_rows(mma_dkv, gmem_copy_out, acc_dV, sV, gdV, cKV, Sk, tidx)

    @cute.jit
    def launcher(pQ: cute.Pointer, pK: cute.Pointer, pV: cute.Pointer, pdO: cute.Pointer, pLSE: cute.Pointer,
                 pD: cute.Pointer, pdQ: cute.Pointer, pdK: cute.Pointer, pdV: cute.Pointer, batch: Int32,
                 heads: Int32, kv_heads: Int32, sq: Int32, sk: Int32, scale: Float32, stream: cuda.CUstream):
        def bhsd(p, h, s):  # torch's contiguous (batch, heads, seq, head_dim)
            return cute.make_tensor(p, cute.make_ordered_layout((batch, h, s, D), order=(3, 2, 1, 0)))

        def bhs(p):
            return cute.make_tensor(p, cute.make_ordered_layout((batch, heads, sq), order=(2, 1, 0)))

        mQ, mdO, mdQ = bhsd(pQ, heads, sq), bhsd(pdO, heads, sq), bhsd(pdQ, heads, sq)
        mK, mV = bhsd(pK, kv_heads, sk), bhsd(pV, kv_heads, sk)
        mdK, mdV = bhsd(pdK, kv_heads, sk), bhsd(pdV, kv_heads, sk)

        # 8 x 64 smem atoms, swizzled so that ldmatrix reads them without bank conflicts, also
        # transposed
        atom = cute.make_composed_layout(cute.make_swizzle(3, 3, 3), 0, cute.make_layout((8, 64), stride=(64, 1)))
        sQ_layout = cute.tile_to_shape(atom, (M_BLOCK, D), (0, 1))
        sK_layout = cute.tile_to_shape(atom, (N_BLOCK, D), (0, 1))
        sP_layout = cute.tile_to_shape(atom, (M_BLOCK, N_BLOCK), (0, 1))

        @cute.struct
        class SharedStorage:
            sQ: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sQ_layout)], 1024]
            sdO: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sQ_layout)], 1024]
            sK: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sK_layout)], 1024]
            sV: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sK_layout)], 1024]
            sP: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sP_layout)], 1024]
            sdS: cute.struct.Align[cute.struct.MemRange[elem, cute.cosize(sP_layout)], 1024]

        # global to smem with 128-bit cp.async, and smem to global for dK and dV: 8 threads per row of 64
        copy_bits = 128
        thr_layout = cute.make_layout((THREADS // 8, 8), stride=(8, 1))
        val_layout = cute.make_layout((1, copy_bits // elem.width))
        gmem_copy = cute.make_tiled_copy_tv(
            cute.make_copy_atom(cpasync.CopyG2SOp(cache_mode=cpasync.LoadCacheMode.GLOBAL), elem,
                                num_bits_per_copy=copy_bits), thr_layout, val_layout)
        gmem_copy_out = cute.make_tiled_copy_tv(
            cute.make_copy_atom(cute.nvgpu.CopyUniversalOp(), elem, num_bits_per_copy=copy_bits),
            thr_layout, val_layout)

        def tiled_mma(warps_m, warps_n):
            return cute.make_tiled_mma(warp.MmaF16BF16Op(elem, Float32, (16, 8, 16)), (warps_m, warps_n, 1),
                                       permutation_mnk=(16 * warps_m, 16 * warps_n, 16))

        # S and dP are 64 x 64: a warp takes 16 rows. dK, dV and dQ are 64 x D: at head dim 128
        # a warp takes a 32 x 32 tile, which reads less of smem than 16 x 64 does (flash-attention's
        # layout too). At head dim 64 that layout takes the kernel past 128 registers, the most
        # that lets two CTAs share an SM.
        warps_64xD = (2, 4) if D == 128 else (4, 2)

        grid = (cute.ceil_div(sk, N_BLOCK), kv_heads, batch)
        kernel(mQ, mK, mV, mdO, bhs(pLSE), bhs(pD), mdQ, mdK, mdV, scale, scale * LOG2_E, sQ_layout, sK_layout,
               sP_layout, gmem_copy, gmem_copy_out, tiled_mma(4, 2), tiled_mma(*warps_64xD), tiled_mma(*warps_64xD),
               SharedStorage).launch(grid=grid, block=(THREADS, 1, 1), stream=stream)

    # any address will do: every tensor is promised 16-byte alignment, which the wrapper checks
    types = (elem,) * 4 + (Float32,) * 3 + (elem,) * 2
    p = [make_ptr(t, 4096, cute.AddressSpace.gmem, assumed_align=16) for t in types]
    one = Int32(1)
    return cute.compile(launcher, *p, one, one, one, one, one, Float32(1.0), cuda.CUstream(0))


def attention_bwd_builder(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, o: torch.Tensor, do: torch.Tensor,
                          lse: torch.Tensor, *, is_causal: bool = False, scale: float | None = None) -> Callable:
    """The backward for these shapes and dtype. q, k, v are attention_fwd_builder's inputs, o
    its output, do the output's gradient and lse the float32 log-sum-exp it wrote. Returns
    fn(q, k, v, o, do, lse, *, out), which writes dq, dk and dv to the tensors of out = (dq, dk, dv)."""
    assert q.dtype in CUTE_DTYPES and q.dtype == k.dtype == v.dtype == o.dtype == do.dtype
    batch, heads, sq, d = q.shape
    _, kv_heads, sk, _ = k.shape
    assert d in (64, 128), "head dims 64 and 128"
    assert k.shape == v.shape == (batch, kv_heads, sk, d) and heads % kv_heads == 0
    assert o.shape == do.shape == q.shape and lse.shape == q.shape[:3] and lse.dtype == torch.float32
    assert sq > 0 and sk > 0
    assert q.numel() < 2**31 and k.numel() < 2**31  # the kernel indexes with 32-bit integers
    scale = d**-0.5 if scale is None else scale
    assert scale > 0
    shapes = (q.shape, k.shape)
    compiled = compile_kernel(q.dtype, d, is_causal)
    elem = CUTE_DTYPES[q.dtype]

    # D = rowsum(dO O), the float32 dQ buffer, and the kernel that scales and rounds it
    delta = reduction_builder(DOT, do, o, dims=(3,), outs_like=(torch.empty(q.shape[:3], device="meta"),))
    d_buf = torch.empty(q.shape[:3], dtype=torch.float32, device=q.device)
    dq_buf = torch.empty(q.shape, dtype=torch.float32, device=q.device)
    scale_t = torch.tensor(scale, dtype=torch.float32, device=q.device)
    finish_dq = elementwise_builder(scaled, dq_buf, scale_t, out_like=q, common_dtype=torch.float32)

    def kernel_wrapper(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, o: torch.Tensor, do: torch.Tensor,
                       lse: torch.Tensor, *, out: tuple) -> tuple:
        # The kernel takes pointers and shapes; it does not check them against the tensors.
        dq, dk, dv = out
        assert (q.shape, k.shape) == shapes and v.shape == k.shape and o.shape == do.shape == q.shape
        assert dq.shape == q.shape and dk.shape == dv.shape == k.shape and lse.shape == q.shape[:3]
        assert all(t.dtype == q.dtype for t in (k, v, o, do, dq, dk, dv)) and lse.dtype == torch.float32
        tensors = (q, k, v, do, lse, d_buf, dq_buf, dk, dv)
        for t in tensors:
            assert t.is_contiguous() and t.data_ptr() % 16 == 0
        delta(do, o, out=(d_buf,))
        dq_buf.zero_()
        p = [make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=16)
             for t, e in zip(tensors, (elem,) * 4 + (Float32,) * 3 + (elem,) * 2)]
        compiled(*p, batch, heads, kv_heads, sq, sk, scale, cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        finish_dq(dq_buf, scale_t, out=dq)
        return out

    return kernel_wrapper
