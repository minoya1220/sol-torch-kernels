"""Kimi Delta Attention forward, chunked, for sm120: bf16 q, k, v, g and beta, a float32
state. The recurrence it computes is in sol_eval/kda.py.

Each CTA takes one batch, one head and BV = 64 columns of the state and of o, and walks the
sequence in chunks of C = 32 tokens, the state S (d_k x BV) in float32 registers between
chunks. With G the cumulative sum of g within the chunk, the chunk's work is the WY form of
fla's chunk_kda:

    Akk[i, j] = beta_i sum_d k_id k_jd exp(G_id - G_jd)     j < i
    Aqk[i, j] =        sum_d q_id k_jd exp(G_id - G_jd)     j <= i
    T  = (I + Akk)^-1
    w  = T (beta k exp(G)),  u = T (beta v)
    vn = u - w S
    o  = scale (q exp(G)) S + scale Aqk vn
    S' = exp(G_last) S + (k exp(G_last - G))^T vn

Every product of matrices but A's diagonal blocks (below) runs on the tensor cores
(mma.sync 16x8x16, bf16 operands, float32 accumulation), which is what sm120 has: no wgmma
and no tcgen05. Its operands, the state among them, are rounded to bf16; the state itself
and every accumulator stay float32.

exp(G_i - G_j) does not factor into exp(G_i) exp(-G_j) safely: under a strong gate exp(-G_j)
overflows float32 within a chunk. So the chunk is split into two halves of 16 tokens. The
block of A with i in the second half and j in the first factors through the gate at token 15,
exp(G_i - G_15) exp(G_15 - G_j), both at most 1, and runs on the tensor cores. The two blocks
on the diagonal are computed in float32 with an exp per term. Every other exponent is of a
difference that is at most 0.

T is lower triangular with a unit diagonal, so each of its columns is a forward substitution
that needs nothing from the others: one warp computes T, a column per lane.

The sequence length and the batch and head counts are run-time values, so one compile serves
every shape with the same head dim and the same choice of initial state.
"""

import math
from collections.abc import Callable
from functools import lru_cache
from types import SimpleNamespace

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import BFloat16, Float32, Int32
from cutlass.cute.nvgpu import cpasync, warp
from cutlass.cute.runtime import make_ptr

THREADS = 128  # 4 warps, 2 x 2 over each product's rows and columns
C = 32         # tokens per chunk
HALF = 16      # tokens per half chunk
BV = 64        # columns of the state and of o per CTA
LOG2_E = math.log2(math.e)


@lru_cache(maxsize=None)
def compile_kernel(dim: int, has_h0: bool):
    """The kernel for one head dim (d_k = d_v) and one choice of initial state. Shapes are
    passed at run time."""
    K = dim
    scale = K**-0.5

    @cute.jit
    def gemm(s: SimpleNamespace, acc: cute.Tensor, sA: cute.Tensor, sB: cute.Tensor,
             a_t: cutlass.Constexpr, b_t: cutlass.Constexpr):
        """acc += A B^T, with A an (M, R) and B an (N, R) view of shared memory. a_t and b_t
        say that the view's R is not its contiguous dim, so that ldmatrix reads it transposed."""
        copy_A = s.copy_A_t if cutlass.const_expr(a_t) else s.copy_A
        copy_B = s.copy_B_t if cutlass.const_expr(b_t) else s.copy_B
        thr_mma = s.tiled_mma.get_slice(s.tidx)
        rA = thr_mma.make_fragment_A(thr_mma.partition_A(sA))
        rB = thr_mma.make_fragment_B(thr_mma.partition_B(sB))
        thr_A, thr_B = copy_A.get_slice(s.tidx), copy_B.get_slice(s.tidx)
        tsA, trA = thr_A.partition_S(sA), thr_A.retile(rA)
        tsB, trB = thr_B.partition_S(sB), thr_B.retile(rB)
        for r in cutlass.range_constexpr(cute.size(tsA.shape[2])):
            cute.copy(copy_A, tsA[None, None, r], trA[None, None, r])
            cute.copy(copy_B, tsB[None, None, r], trB[None, None, r])
            cute.gemm(s.tiled_mma, acc, rA[None, None, r], rB[None, None, r], acc)

    def new_acc(s, M, N):
        acc = cute.make_rmem_tensor(s.tiled_mma.get_slice(s.tidx).partition_shape_C((M, N)), Float32)
        acc.fill(0.0)
        return acc

    def coords(s, M, N):
        """For each accumulator element of an (M, N) product, its (row, column)."""
        return s.tiled_mma.get_slice(s.tidx).partition_C(cute.make_identity_tensor((M, N)))

    @cute.jit
    def store_bf16(s, acc: cute.Tensor, sX: cute.Tensor, M: cutlass.Constexpr, N: cutlass.Constexpr):
        """sX = acc rounded to bf16, elementwise."""
        r16 = cute.make_fragment_like(acc, BFloat16)
        r16.store(acc.load().to(BFloat16))
        c = coords(s, M, N)
        for i in cutlass.range_constexpr(cute.size(acc)):
            row, col = c[i]
            sX[row, col] = r16[i]

    @cute.jit
    def load_chunk(s: SimpleNamespace, chunk: Int32):
        """q, k and v to shared memory with cp.async, zero past the sequence's end; beta, and
        G = the cumulative sum of g in the chunk, one column per thread. Past the end, beta
        and g are zero, so G's last row is the last token's."""
        t0 = chunk * C
        thr = s.gmem_copy.get_slice(s.tidx)
        gq = cute.local_tile(s.mq[s.batch, None, s.head, None], (C, K), (chunk, 0))
        gk = cute.local_tile(s.mk[s.batch, None, s.head, None], (C, K), (chunk, 0))
        gv = cute.local_tile(s.mv[s.batch, None, s.head, None], (C, BV), (chunk, s.vblk))
        cqk = thr.partition_S(cute.local_tile(cute.make_identity_tensor((s.seq, K)), (C, K), (chunk, 0)))
        cv = thr.partition_S(cute.local_tile(cute.make_identity_tensor((s.seq, BV)), (C, BV), (chunk, 0)))
        tgq, tsq = thr.partition_S(gq), thr.partition_D(s.sq)
        tgk, tsk = thr.partition_S(gk), thr.partition_D(s.sk)
        tgv, tsv = thr.partition_S(gv), thr.partition_D(s.sv)
        for m in cutlass.range_constexpr(cute.size(tsq.shape[1])):
            if cqk[0, m, 0][0] < s.seq:
                cute.copy(s.gmem_copy, tgq[None, m, None], tsq[None, m, None])
                cute.copy(s.gmem_copy, tgk[None, m, None], tsk[None, m, None])
            else:
                tsq[None, m, None].fill(0)
                tsk[None, m, None].fill(0)
        for m in cutlass.range_constexpr(cute.size(tsv.shape[1])):
            if cv[0, m, 0][0] < s.seq:
                cute.copy(s.gmem_copy, tgv[None, m, None], tsv[None, m, None])
            else:
                tsv[None, m, None].fill(0)
        cute.arch.cp_async_commit_group()

        if s.tidx < C:
            b = Float32(0.0)
            if t0 + s.tidx < s.seq:
                b = s.mbeta[s.batch, t0 + s.tidx, s.head].to(Float32)
            s.sbeta[s.tidx] = b
        if s.tidx < K:
            G = Float32(0.0)
            for i in cutlass.range_constexpr(C):
                if t0 + i < s.seq:
                    G = G + s.mg[s.batch, t0 + i, s.head, s.tidx].to(Float32)
                s.sG[i, s.tidx] = G * LOG2_E
        cute.arch.cp_async_wait_group(0)
        cute.arch.sync_threads()

    @cute.jit
    def scale_v(s: SimpleNamespace):
        """v = beta v, in place."""
        for e in range(s.tidx, C * BV, THREADS):
            i, c = e // BV, e % BV
            s.sv[i, c] = BFloat16(s.sbeta[i] * s.sv[i, c].to(Float32))

    @cute.jit
    def split_operands(s: SimpleNamespace):
        """The operands of A's off-diagonal block: q and k of the second half times
        exp(G - G_15), k of the first half times exp(G_15 - G), zero elsewhere."""
        for e in range(s.tidx, C * K, THREADS):
            i, d = e // K, e % K
            kx = Float32(0.0)
            qx = Float32(0.0)
            kb = Float32(0.0)
            if i >= HALF:
                f = cute.math.exp2(s.sG[i, d] - s.sG[HALF - 1, d], fastmath=True)
                kx = s.sk[i, d].to(Float32) * f
                qx = s.sq[i, d].to(Float32) * f
            else:
                kb = s.sk[i, d].to(Float32) * cute.math.exp2(s.sG[HALF - 1, d] - s.sG[i, d], fastmath=True)
            s.sKx[i, d] = BFloat16(kx)
            s.sQx[i, d] = BFloat16(qx)
            s.sKb[i, d] = BFloat16(kb)

    @cute.jit
    def off_diagonal(s: SimpleNamespace):
        """A's block with i in the second half and j in the first, on the tensor cores. The
        rest of each product is zero, since the operands' other rows are."""
        acc_kk = new_acc(s, C, C)
        acc_qk = new_acc(s, C, C)
        gemm(s, acc_kk, s.sKx, s.sKb, False, False)
        gemm(s, acc_qk, s.sQx, s.sKb, False, False)
        c = coords(s, C, C)
        for n in cutlass.range_constexpr(cute.size(acc_kk)):
            row, col = c[n]
            s.sA[row, col] = s.sbeta[row] * acc_kk[n]
        store_bf16(s, acc_qk, s.sAqk, C, C)

    @cute.jit
    def diagonal(s: SimpleNamespace):
        """A's two diagonal blocks, in float32 with an exp per term."""
        for e in range(s.tidx, C * HALF, THREADS):
            i = e // HALF
            j = (i // HALF) * HALF + e % HALF
            if j <= i:
                akk = Float32(0.0)
                aqk = Float32(0.0)
                for d in cutlass.range_constexpr(K):
                    kj = s.sk[j, d].to(Float32) * cute.math.exp2(s.sG[i, d] - s.sG[j, d], fastmath=True)
                    akk = akk + s.sk[i, d].to(Float32) * kj
                    aqk = aqk + s.sq[i, d].to(Float32) * kj
                s.sAqk[i, j] = BFloat16(aqk)
                if j < i:
                    s.sA[i, j] = s.sbeta[i] * akk

    @cute.jit
    def invert(s: SimpleNamespace):
        """T = (I + Akk)^-1, one column per lane of warp 0: column c of T is the forward
        substitution T[i, c] = [i == c] - sum_{j < i} Akk[i, j] T[j, c]."""
        if s.tidx < C:
            t = cute.make_rmem_tensor(C, Float32)
            for i in cutlass.range_constexpr(C):
                x = Float32(0.0)
                if s.tidx == i:
                    x = Float32(1.0)
                for j in cutlass.range_constexpr(i):
                    x = x - s.sA[i, j] * t[j]
                t[i] = x
                s.sT[i, s.tidx] = BFloat16(x)

    @cute.jit
    def decay_operands(s: SimpleNamespace):
        """beta k exp(G) over the off-diagonal k, q exp(G) over the off-diagonal q, and
        k exp(G_last - G) over the first half's k."""
        for e in range(s.tidx, C * K, THREADS):
            i, d = e // K, e % K
            kf = s.sk[i, d].to(Float32)
            decay = cute.math.exp2(s.sG[i, d], fastmath=True)
            s.sKx[i, d] = BFloat16(s.sbeta[i] * kf * decay)
            s.sQx[i, d] = BFloat16(s.sq[i, d].to(Float32) * decay)
            s.sKb[i, d] = BFloat16(kf * cute.math.exp2(s.sG[C - 1, d] - s.sG[i, d], fastmath=True))

    @cute.jit
    def store_o(s: SimpleNamespace, chunk: Int32):
        """o from shared memory to global, 128 bits a thread at a time, the rows before the
        sequence's end."""
        thr = s.gmem_store.get_slice(s.tidx)
        go = cute.local_tile(s.mo[s.batch, None, s.head, None], (C, BV), (chunk, s.vblk))
        tso, tgo = thr.partition_S(s.so), thr.partition_D(go)
        tro = cute.make_fragment_like(tgo, BFloat16)
        cute.copy(s.gmem_store, tso, tro)
        co = thr.partition_D(cute.local_tile(cute.make_identity_tensor((s.seq, BV)), (C, BV), (chunk, 0)))
        for m in cutlass.range_constexpr(cute.size(tgo.shape[1])):
            if co[0, m, 0][0] < s.seq:
                cute.copy(s.gmem_store, tro[None, m, None], tgo[None, m, None])

    @cute.jit
    def chunk_step(s: SimpleNamespace, chunk: Int32, acc_S: cute.Tensor):
        """One chunk: o for its tokens, and the state moved past them."""
        load_chunk(s, chunk)
        scale_v(s)
        split_operands(s)
        cute.arch.sync_threads()
        off_diagonal(s)
        cute.arch.sync_threads()
        diagonal(s)
        cute.arch.sync_threads()
        invert(s)
        decay_operands(s)
        cute.arch.sync_threads()

        # w = T (beta k exp(G)), to shared memory over q; u = T (beta v), in registers
        acc_w = new_acc(s, C, K)
        gemm(s, acc_w, s.sT, t_view(s.sKx, C, K), False, True)
        store_bf16(s, acc_w, s.sw, C, K)
        acc_u = new_acc(s, C, BV)
        gemm(s, acc_u, s.sT, t_view(s.sv, C, BV), False, True)
        cute.arch.sync_threads()

        # vn = u - w S
        acc_wS = new_acc(s, C, BV)
        gemm(s, acc_wS, s.sw, t_view(s.sS, K, BV), False, True)
        acc_u.store(acc_u.load() - acc_wS.load())
        store_bf16(s, acc_u, s.sVn, C, BV)
        cute.arch.sync_threads()

        # o = scale ((q exp(G)) S + Aqk vn), through shared memory over k
        acc_o = new_acc(s, C, BV)
        gemm(s, acc_o, s.sQx, t_view(s.sS, K, BV), False, True)
        gemm(s, acc_o, s.sAqk, t_view(s.sVn, C, BV), False, True)
        acc_o.store(acc_o.load() * scale)
        store_bf16(s, acc_o, s.so, C, BV)
        cute.arch.sync_threads()
        store_o(s, chunk)

        # S' = exp(G_last) S + (k exp(G_last - G))^T vn
        cS = coords(s, K, BV)
        for n in cutlass.range_constexpr(cute.size(acc_S)):
            row, _ = cS[n]
            acc_S[n] = acc_S[n] * cute.math.exp2(s.sG[C - 1, row], fastmath=True)
        gemm(s, acc_S, t_view(s.sKb, C, K), t_view(s.sVn, C, BV), True, True)
        store_bf16(s, acc_S, s.sS, K, BV)
        cute.arch.sync_threads()

    @cute.jit
    def load_state(s: SimpleNamespace, acc_S: cute.Tensor):
        """The state from h0, or zero, in float32 registers and as bf16 in shared memory."""
        if cutlass.const_expr(has_h0):
            c = coords(s, K, BV)
            for n in cutlass.range_constexpr(cute.size(acc_S)):
                row, col = c[n]
                acc_S[n] = s.mh0[s.batch, s.head, row, s.v0 + col]
        store_bf16(s, acc_S, s.sS, K, BV)

    @cute.jit
    def store_state(mht: cute.Tensor, tiled_mma: cute.TiledMma, tidx: Int32, batch: Int32, head: Int32,
                    v0: Int32, acc_S: cute.Tensor):
        """The final state to global memory. It takes plain values rather than the namespace,
        whose fields the loop over chunks has rebound to values inside the loop."""
        c = tiled_mma.get_slice(tidx).partition_C(cute.make_identity_tensor((K, BV)))
        for n in cutlass.range_constexpr(cute.size(acc_S)):
            row, col = c[n]
            mht[batch, head, row, v0 + col] = acc_S[n]

    def t_view(x, rows, cols):
        """The (cols, rows) transpose of a (rows, cols) shared-memory tensor."""
        return cute.composition(x, cute.make_layout((cols, rows), stride=(rows, 1)))

    def ldmatrix(transpose):
        return cute.make_copy_atom(warp.LdMatrix8x8x16bOp(transpose=transpose, num_matrices=4), BFloat16)

    @cute.kernel
    def kernel(mq: cute.Tensor, mk: cute.Tensor, mv: cute.Tensor, mg: cute.Tensor, mbeta: cute.Tensor,
               mh0: cute.Tensor, mo: cute.Tensor, mht: cute.Tensor,
               wide: cute.ComposedLayout, square: cute.ComposedLayout, state: cute.ComposedLayout,
               tile_v: cute.ComposedLayout, gmem_copy: cute.TiledCopy, gmem_store: cute.TiledCopy,
               tiled_mma: cute.TiledMma, SharedStorage: cutlass.Constexpr):
        tidx, _, _ = cute.arch.thread_idx()
        vblk, head, batch = cute.arch.block_idx()

        storage = cutlass.memory.SmemAllocator().allocate(SharedStorage)
        sq = storage.sq.get_tensor(wide)
        sk = storage.sk.get_tensor(wide)
        s = SimpleNamespace(
            tidx=tidx, batch=batch, head=head, vblk=vblk, v0=vblk * BV, seq=mq.shape[1],
            mq=mq, mk=mk, mv=mv, mg=mg, mbeta=mbeta, mh0=mh0, mo=mo, mht=mht,
            gmem_copy=gmem_copy, gmem_store=gmem_store, tiled_mma=tiled_mma, 
            copy_A=cute.make_tiled_copy_A(ldmatrix(False), tiled_mma),
            copy_A_t=cute.make_tiled_copy_A(ldmatrix(True), tiled_mma),
            copy_B=cute.make_tiled_copy_B(ldmatrix(False), tiled_mma),
            copy_B_t=cute.make_tiled_copy_B(ldmatrix(True), tiled_mma),
            sq=sq, sk=sk,
            sw=cute.make_tensor(sq.iterator, wide),     # w, over q once q is no longer read
            so=cute.make_tensor(sk.iterator, tile_v),   # o, over k likewise
            sv=storage.sv.get_tensor(tile_v),           # v, then beta v
            sKx=storage.sKx.get_tensor(wide),           # k exp(G - G_15), then beta k exp(G)
            sQx=storage.sQx.get_tensor(wide),           # q exp(G - G_15), then q exp(G)
            sKb=storage.sKb.get_tensor(wide),           # k exp(G_15 - G), then k exp(G_last - G)
            sAqk=storage.sAqk.get_tensor(square),
            sT=storage.sT.get_tensor(square),
            sS=storage.sS.get_tensor(state),            # the state at the chunk's start, bf16
            sVn=storage.sVn.get_tensor(tile_v),
            # float32 and row-major. G's rows are padded by one, so that the threads reading
            # one column of G read different banks.
            sG=storage.sG.get_tensor(cute.make_layout((C, K), stride=(K + 1, 1))),  # G log2(e)
            sA=storage.sA.get_tensor(cute.make_layout((C, C), stride=(C, 1))),      # Akk
            sbeta=storage.sbeta.get_tensor(cute.make_layout(C)),
        )
        acc_S = new_acc(s, K, BV)  # the state, float32

        load_state(s, acc_S)
        for chunk in range(0, cute.ceil_div(s.seq, C), 1):
            chunk_step(s, chunk, acc_S)
        store_state(mht, tiled_mma, tidx, batch, head, vblk * BV, acc_S)

    @cute.jit
    def launcher(pq: cute.Pointer, pk: cute.Pointer, pv: cute.Pointer, pg: cute.Pointer, pbeta: cute.Pointer,
                 ph0: cute.Pointer, po: cute.Pointer, pht: cute.Pointer, batch: Int32, seq: Int32, heads: Int32,
                 stream: cuda.CUstream):
        def bthd(p):  # fla's (batch, seq, heads, dim), contiguous
            return cute.make_tensor(p, cute.make_ordered_layout((batch, seq, heads, K), order=(3, 2, 1, 0)))

        def bhkv(p):  # the state, (batch, heads, d_k, d_v), contiguous
            return cute.make_tensor(p, cute.make_ordered_layout((batch, heads, K, K), order=(3, 2, 1, 0)))

        mbeta = cute.make_tensor(pbeta, cute.make_ordered_layout((batch, seq, heads), order=(2, 1, 0)))

        # 8 x 64 and 8 x 32 bf16 atoms, swizzled so that ldmatrix reads them without bank conflicts
        atom64 = cute.make_composed_layout(cute.make_swizzle(3, 3, 3), 0, cute.make_layout((8, 64), stride=(64, 1)))
        atom32 = cute.make_composed_layout(cute.make_swizzle(2, 3, 3), 0, cute.make_layout((8, 32), stride=(32, 1)))
        wide = cute.tile_to_shape(atom64, (C, K), (0, 1))
        square = cute.tile_to_shape(atom32, (C, C), (0, 1))
        state = cute.tile_to_shape(atom64, (K, BV), (0, 1))
        tile_v = cute.tile_to_shape(atom64, (C, BV), (0, 1))

        @cute.struct
        class SharedStorage:
            sq: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sk: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sKx: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sQx: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sKb: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sS: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(state)], 1024]
            sv: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(tile_v)], 1024]
            sVn: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(tile_v)], 1024]
            sAqk: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(square)], 1024]
            sT: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(square)], 1024]
            sG: cute.struct.Align[cute.struct.MemRange[Float32, C * (K + 1)], 16]
            sA: cute.struct.Align[cute.struct.MemRange[Float32, C * C], 16]
            sbeta: cute.struct.Align[cute.struct.MemRange[Float32, C], 16]

        # global to shared memory with 128-bit cp.async, and shared to global for o: 8 threads per row of 64
        copy_bits = 128
        thr_layout = cute.make_layout((THREADS // 8, 8), stride=(8, 1))
        val_layout = cute.make_layout((1, copy_bits // 16))
        gmem_copy = cute.make_tiled_copy_tv(
            cute.make_copy_atom(cpasync.CopyG2SOp(cache_mode=cpasync.LoadCacheMode.GLOBAL), BFloat16,
                                num_bits_per_copy=copy_bits), thr_layout, val_layout)
        gmem_store = cute.make_tiled_copy_tv(
            cute.make_copy_atom(cute.nvgpu.CopyUniversalOp(), BFloat16, num_bits_per_copy=copy_bits),
            thr_layout, val_layout)

        tiled_mma = cute.make_tiled_mma(warp.MmaF16BF16Op(BFloat16, Float32, (16, 8, 16)), (2, 2, 1),
                                        permutation_mnk=(32, 32, 16))

        mh0 = bhkv(ph0)
        kernel(bthd(pq), bthd(pk), bthd(pv), bthd(pg), mbeta, mh0, bthd(po), bhkv(pht),
               wide, square, state, tile_v, gmem_copy, gmem_store, tiled_mma, SharedStorage).launch(
            grid=(K // BV, heads, batch), block=(THREADS, 1, 1), stream=stream)

    # any address will do: every tensor is promised 16-byte alignment, which the wrapper checks
    elems = (BFloat16,) * 5 + (Float32, BFloat16, Float32)
    p = [make_ptr(e, 4096, cute.AddressSpace.gmem, assumed_align=16) for e in elems]
    one = Int32(1)
    return cute.compile(launcher, *p, one, one, one, cuda.CUstream(0))


def kda_fwd_builder(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, g: torch.Tensor, beta: torch.Tensor,
                    h0: torch.Tensor | None = None) -> Callable:
    """The kernel for these shapes. q, k, v and g are bf16 (batch, seq, heads, dim), beta bf16
    (batch, seq, heads), h0 float32 (batch, heads, dim, dim) or None, all contiguous, with
    d_k = d_v = dim, 64 or 128, and g <= 0 (the gate in log space). Returns fn(q, k, v, g, beta, h0=None, *, out), which writes o
    and the final state to out = (o, ht), o bf16 like v and ht float32 like h0."""
    batch, seq, heads, dim = q.shape
    assert dim in (64, 128), "head dims 64 and 128"
    assert k.shape == v.shape == g.shape == q.shape and beta.shape == q.shape[:3]
    assert seq > 0
    assert q.numel() < 2**31  # the kernel indexes with 32-bit integers
    for t in (q, k, v, g, beta):
        assert t.dtype == torch.bfloat16
    has_h0 = h0 is not None
    state_shape = (batch, heads, dim, dim)
    assert not has_h0 or (h0.shape == state_shape and h0.dtype == torch.float32)
    shapes = tuple(t.shape for t in (q, k, v, g, beta))
    compiled = compile_kernel(dim, has_h0)
    elems = (BFloat16,) * 5 + (Float32, BFloat16, Float32)

    def kernel_wrapper(q, k, v, g, beta, h0=None, *, out):
        # The kernel takes pointers and shapes; it does not check them against the tensors.
        assert tuple(t.shape for t in (q, k, v, g, beta)) == shapes and (h0 is not None) == has_h0
        assert all(t.dtype == torch.bfloat16 for t in (q, k, v, g, beta))
        o, ht = out
        assert o.shape == v.shape and o.dtype == torch.bfloat16
        assert ht.shape == state_shape and ht.dtype == torch.float32
        if has_h0:
            assert h0.shape == state_shape and h0.dtype == torch.float32
        tensors = (q, k, v, g, beta, h0 if has_h0 else ht, o, ht)  # without h0, the kernel never reads its pointer
        for t in tensors:
            assert t.is_contiguous() and t.data_ptr() % 16 == 0
        p = [make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=16) for t, e in zip(tensors, elems)]
        compiled(*p, batch, seq, heads, cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return kernel_wrapper
