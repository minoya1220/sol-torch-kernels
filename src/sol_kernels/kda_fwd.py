"""Kimi Delta Attention forward, chunked, for sm120: bf16 q, k, v, g and beta, a float32
state. The recurrence it computes is in sol_eval/kda.py.

Each CTA takes one batch and one head, with a warp per 16 columns of the state (4 warps at
d = 64, 8 at d = 128), and walks the sequence in chunks of C = 32 tokens, the state S (d_k x
d_v) in float32 registers between chunks. With G the cumulative sum of g within the chunk,
the chunk's work is the WY form of fla's chunk_kda:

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

Each warp holds 16 rows of S^T, the state transposed, across all of d_k. That makes S^T, and
vn^T after it, the A operand of the products with the state straight from registers: the state
never passes through shared memory. The products that do not involve v (A, w) are the same for
every column of the state; a group of 4 warps computes each, and at d = 128 the two groups
split them.

The sequence length and the batch and head counts are run-time values, so one compile serves
every shape with the same head dim and the same choice of initial state.

With few (batch, head) pairs that kernel leaves most of the card's 36 SMs idle, and its time
is the sequence's chunks one after another, about 4 ms at T = 8192 however few heads there
are. So it can take a split path of two kernels instead. "prep" runs a CTA per chunk, all
at once, and writes each chunk's A-side results to scratch memory: w, u, q exp(G),
k exp(G_last - G), Aqk and G_last. "state" then walks the chunks with only the products with
the state left, and splits the state's columns across CTAs, since each column of S evolves on
its own, and loads each chunk's scratch while it computes the one before. prep keeps its
shared memory under 48 KB at d = 128, so that two of its CTAs share an SM. Both do the fused
kernel's arithmetic with its roundings, and so give its output bit for bit.

On the card (2dd0cee) the split path beat the fused kernel at every shape measured at d = 128,
4 to 128 pairs: 3.9x at 4 pairs and 1.12x to 1.14x from 32 up. At d = 64 it won up to 32
pairs (1.64x at 32) and lost at 64 and 128 (0.94x to 0.95x). So kda_fwd_builder takes it at d = 128, and at d = 64
below 64 pairs (SPLIT_BELOW), unless its scratch memory would pass SPLIT_SCRATCH_LIMIT.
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

C = 32     # tokens per chunk
HALF = 16  # tokens per half chunk
GROUP = 128  # threads in a group of 4 warps, the unit of the chunk's own products
LOG2_E = math.log2(math.e)


@lru_cache(maxsize=None)
def compile_kernel(dim: int, has_h0: bool, part: str = "fused", slice_warps: int = 0):
    """The kernel for one head dim (d_k = d_v) and one choice of initial state. Shapes are
    passed at run time. part is "fused", the one-CTA-per-head kernel, or one of the two
    kernels of the split path: "prep", which computes each chunk's own products, a CTA per
    chunk, and "state", which carries the state, a CTA per slice of slice_warps * 16 of its
    columns (see kda_fwd_builder)."""
    K = dim
    scale = K**-0.5
    WARPS = K // 16  # a warp per 16 columns of the state
    THREADS = 32 * WARPS
    GROUPS = THREADS // GROUP

    @cute.jit
    def gemm(m: SimpleNamespace, t: Int32, acc: cute.Tensor, sA: cute.Tensor, sB: cute.Tensor,
             a_t: cutlass.Constexpr, b_t: cutlass.Constexpr):
        """acc += A B^T with m's tiled mma, run by thread t of its threads, with A an (M, R)
        and B an (N, R) view of shared memory. a_t and b_t say that the view's R is not its
        contiguous dim, so that ldmatrix reads it transposed."""
        copy_A = m.copy_A_t if cutlass.const_expr(a_t) else m.copy_A
        copy_B = m.copy_B_t if cutlass.const_expr(b_t) else m.copy_B
        thr_mma = m.mma.get_slice(t)
        rA = thr_mma.make_fragment_A(thr_mma.partition_A(sA))
        rB = thr_mma.make_fragment_B(thr_mma.partition_B(sB))
        thr_A, thr_B = copy_A.get_slice(t), copy_B.get_slice(t)
        tsA, trA = thr_A.partition_S(sA), thr_A.retile(rA)
        tsB, trB = thr_B.partition_S(sB), thr_B.retile(rB)
        for r in cutlass.range_constexpr(cute.size(tsA.shape[2])):
            cute.copy(copy_A, tsA[None, None, r], trA[None, None, r])
            cute.copy(copy_B, tsB[None, None, r], trB[None, None, r])
            cute.gemm(m.mma, acc, rA[None, None, r], rB[None, None, r], acc)

    @cute.jit
    def gemm_reg(m: SimpleNamespace, t: Int32, acc: cute.Tensor, rA: cute.Tensor, sB: cute.Tensor,
                 b_t: cutlass.Constexpr):
        """acc += A B^T as in gemm, with A already in registers (from as_operand_A)."""
        copy_B = m.copy_B_t if cutlass.const_expr(b_t) else m.copy_B
        thr_mma = m.mma.get_slice(t)
        rB = thr_mma.make_fragment_B(thr_mma.partition_B(sB))
        thr_B = copy_B.get_slice(t)
        tsB, trB = thr_B.partition_S(sB), thr_B.retile(rB)
        for r in cutlass.range_constexpr(cute.size(tsB.shape[2])):
            cute.copy(copy_B, tsB[None, None, r], trB[None, None, r])
            cute.gemm(m.mma, acc, rA[None, None, r], rB[None, None, r], acc)

    def as_operand_A(m, t, acc, M, R):
        """An (M, R) accumulator of m's, rounded to bf16, as the A operand of a product over R.
        With one warp across each 16 rows, a thread's accumulator elements of two neighboring
        8-column blocks are its A elements of one 16-column block, in the same order, so this
        is a rounding and a change of shape, with no data moved between threads."""
        r16 = cute.make_fragment_like(acc, BFloat16)
        r16.store(acc.load().to(BFloat16))
        return cute.make_tensor(r16.iterator, cute.make_layout(m.mma.get_slice(t).partition_shape_A((M, R))))

    def new_acc(m, t, M, N):
        acc = cute.make_rmem_tensor(m.mma.get_slice(t).partition_shape_C((M, N)), Float32)
        acc.fill(0.0)
        return acc

    def coords(m, t, M, N):
        """For each accumulator element of an (M, N) product, its (row, column)."""
        return m.mma.get_slice(t).partition_C(cute.make_identity_tensor((M, N)))

    @cute.jit
    def store_bf16(m, t, acc: cute.Tensor, sX: cute.Tensor, M: cutlass.Constexpr, N: cutlass.Constexpr):
        """sX = acc rounded to bf16, elementwise."""
        r16 = cute.make_fragment_like(acc, BFloat16)
        r16.store(acc.load().to(BFloat16))
        c = coords(m, t, M, N)
        for i in cutlass.range_constexpr(cute.size(acc)):
            row, col = c[i]
            sX[row, col] = r16[i]

    @cute.jit
    def load_rows(s: SimpleNamespace, chunk: Int32, mx: cute.Tensor, sx: cute.Tensor):
        """The chunk's rows of mx to sx with cp.async, zero past the sequence's end."""
        thr = s.gmem_copy.get_slice(s.tidx)
        c = thr.partition_S(cute.local_tile(cute.make_identity_tensor((s.seq, K)), (C, K), (chunk, 0)))
        tg = thr.partition_S(cute.local_tile(mx[s.batch, None, s.head, None], (C, K), (chunk, 0)))
        ts = thr.partition_D(sx)
        for m in cutlass.range_constexpr(cute.size(ts.shape[1])):
            if c[0, m, 0][0] < s.seq:
                cute.copy(s.gmem_copy, tg[None, m, None], ts[None, m, None])
            else:
                ts[None, m, None].fill(0)

    @cute.jit
    def load_chunk(s: SimpleNamespace, chunk: Int32, with_v: cutlass.Constexpr = True):
        """q, k and, with_v, v to shared memory with cp.async; beta, and G = the cumulative
        sum of g in the chunk, one column per thread. Past the end, beta and g are zero, so
        G's last row is the last token's."""
        t0 = chunk * C
        load_rows(s, chunk, s.mq, s.sq)
        load_rows(s, chunk, s.mk, s.sk)
        if cutlass.const_expr(with_v):
            load_rows(s, chunk, s.mv, s.sv)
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
    def split_operands(s: SimpleNamespace):
        """v = beta v in place, and the operands of A's off-diagonal block: q and k of the
        second half times exp(G - G_15), k of the first half times exp(G_15 - G), zero
        elsewhere."""
        for e in range(s.tidx, C * K, THREADS):
            i, d = e // K, e % K
            s.sv[i, d] = BFloat16(s.sbeta[i] * s.sv[i, d].to(Float32))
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
    def diagonal(s: SimpleNamespace):
        """A's entries below the diagonal of its two diagonal 16 x 16 blocks, in float32 with
        an exp per term, one entry per thread. The 120 entries of a block are numbered so
        that each 16 of them are rows p + 1 and 15 - p, which together have 16."""
        for e2 in range(s.tidx, 2 * 120, THREADS):
            e = e2 % 120
            p, q = e // 16, e % 16
            i = p + 1
            j = q
            if q > p:
                i = 15 - p
                j = q - p - 1
            base = (e2 // 120) * HALF
            i, j = i + base, j + base
            akk = Float32(0.0)
            aqk = Float32(0.0)
            for d0 in cutlass.range_constexpr(0, K, 8):
                k_i, q_i, k_j = row8(s.sk, i, d0), row8(s.sq, i, d0), row8(s.sk, j, d0)
                G_i, G_j = row8(s.sG, i, d0), row8(s.sG, j, d0)
                for e in cutlass.range_constexpr(8):
                    kj = k_j[e].to(Float32) * cute.math.exp2(G_i[e] - G_j[e], fastmath=True)
                    akk = akk + k_i[e].to(Float32) * kj
                    aqk = aqk + q_i[e].to(Float32) * kj
            s.sAqk[i, j] = BFloat16(aqk)
            s.sA[i, j] = s.sbeta[i] * akk

    def row8(x, row, d0):
        """x[row, d0:d0 + 8] in registers, read 128 bits at a time: the swizzle keeps runs of 8
        bf16 together, and G's rows are padded to a multiple of 4 floats."""
        r = cute.make_rmem_tensor(8, x.element_type)
        cute.autovec_copy(cute.local_tile(x, (1, 8), (row, d0 // 8)), r)
        return r

    @cute.jit
    def aqk_diagonal(s: SimpleNamespace, first: cutlass.Constexpr):
        """Aqk's diagonal, q_i . k_i, on threads first to first + C."""
        if s.tidx >= first:
            if s.tidx < first + C:
                i = s.tidx - first
                x = Float32(0.0)
                for d in cutlass.range_constexpr(K):
                    x = x + s.sq[i, d].to(Float32) * s.sk[i, d].to(Float32)
                s.sAqk[i, i] = BFloat16(x)

    @cute.jit
    def off_diagonal(s: SimpleNamespace):
        """A's block with i in the second half and j in the first, on the tensor cores: Akk on
        the first group of 4 warps, Aqk on the second (both on the one group at d = 64). Only
        that block is stored; the rest of Aqk above the diagonal stays zero."""
        for g in cutlass.range_constexpr(2 // GROUPS):
            which = s.group + g  # 0: Akk from k, 1: Aqk from q
            acc = new_acc(s.oc, s.gtid, C, C)
            gemm(s.oc, s.gtid, acc, cute.local_tile(s.sKQx, (C, K), (0, which)), s.sKb, False, False)
            r16 = cute.make_fragment_like(acc, BFloat16)
            r16.store(acc.load().to(BFloat16))
            c = coords(s.oc, s.gtid, C, C)
            for n in cutlass.range_constexpr(cute.size(acc)):
                row, col = c[n]
                if row >= HALF:
                    if col < HALF:
                        if which == 0:
                            s.sA[row, col] = s.sbeta[row] * acc[n]
                        else:
                            s.sAqk[row, col] = r16[n]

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
        """On every warp but warp 0, which inverts: Aqk's diagonal, q_i . k_i, and then
        beta k exp(G) over the off-diagonal k, q exp(G) over the off-diagonal q, and
        k exp(G_last - G) over the first half's k."""
        aqk_diagonal(s, 32)
        if s.tidx >= 32:
            for e in range(s.tidx - 32, C * K, THREADS - 32):
                i, d = e // K, e % K
                kf = s.sk[i, d].to(Float32)
                decay = cute.math.exp2(s.sG[i, d], fastmath=True)
                s.sKx[i, d] = BFloat16(s.sbeta[i] * kf * decay)
                s.sQx[i, d] = BFloat16(s.sq[i, d].to(Float32) * decay)
                s.sKb[i, d] = BFloat16(kf * cute.math.exp2(s.sG[C - 1, d] - s.sG[i, d], fastmath=True))

    @cute.jit
    def w_product(s: SimpleNamespace):
        """w = T (beta k exp(G)), to shared memory over q, its columns split between the groups."""
        KW = K // GROUPS
        acc = new_acc(s.oc, s.gtid, C, KW)
        kx_t = cute.local_tile(t_view(s.sKx, C, K), (KW, C), (s.group, 0))
        gemm(s.oc, s.gtid, acc, s.sT, kx_t, False, True)
        store_bf16(s.oc, s.gtid, acc, cute.local_tile(s.sw, (C, KW), (0, s.group)), C, KW)

    @cute.jit
    def store_o(s: SimpleNamespace, chunk: Int32):
        """o from shared memory to global, 128 bits a thread at a time, the rows before the
        sequence's end."""
        thr = s.gmem_store.get_slice(s.tidx)
        go = cute.local_tile(s.mo[s.batch, None, s.head, None], (C, K), (chunk, 0))
        tso, tgo = thr.partition_S(s.so), thr.partition_D(go)
        tro = cute.make_fragment_like(tgo, BFloat16)
        cute.copy(s.gmem_store, tso, tro)
        co = thr.partition_D(cute.local_tile(cute.make_identity_tensor((s.seq, K)), (C, K), (chunk, 0)))
        for m in cutlass.range_constexpr(cute.size(tgo.shape[1])):
            if co[0, m, 0][0] < s.seq:
                cute.copy(s.gmem_store, tro[None, m, None], tgo[None, m, None])

    @cute.jit
    def chunk_step(s: SimpleNamespace, chunk: Int32, acc_S: cute.Tensor):
        """One chunk: o for its tokens, and the state moved past them. The state is held
        transposed, S^T (d_v x d_k), so that it is the A operand of w S and q S straight from
        registers; so are the products below, transposed."""
        load_chunk(s, chunk)
        split_operands(s)
        diagonal(s)
        cute.arch.sync_threads()
        off_diagonal(s)
        cute.arch.sync_threads()
        invert(s)
        decay_operands(s)
        cute.arch.sync_threads()

        # w = T (beta k exp(G)) to shared memory; u^T = (beta v)^T T^T in registers
        w_product(s)
        acc_u = new_acc(s.ov, s.tidx, K, C)
        gemm(s.ov, s.tidx, acc_u, t_view(s.sv, C, K), s.sT, True, False)
        cute.arch.sync_threads()

        # vn^T = u^T - S^T w^T
        rS = as_operand_A(s.ov, s.tidx, acc_S, K, K)
        acc_wS = new_acc(s.ov, s.tidx, K, C)
        gemm_reg(s.ov, s.tidx, acc_wS, rS, s.sw, False)
        acc_u.store(acc_u.load() - acc_wS.load())
        rVn = as_operand_A(s.ov, s.tidx, acc_u, K, C)

        # o^T = scale (S^T (q exp(G))^T + vn^T Aqk^T), to global through shared memory over k
        acc_o = new_acc(s.ov, s.tidx, K, C)
        gemm_reg(s.ov, s.tidx, acc_o, rS, s.sQx, False)
        gemm_reg(s.ov, s.tidx, acc_o, rVn, s.sAqk, False)
        acc_o.store(acc_o.load() * scale)
        store_bf16(s.ov, s.tidx, acc_o, t_view(s.so, C, K), K, C)
        cute.arch.sync_threads()
        store_o(s, chunk)

        # S'^T = S^T exp(G_last) + vn^T (k exp(G_last - G))
        cS = coords(s.ov, s.tidx, K, K)
        for n in cutlass.range_constexpr(cute.size(acc_S)):
            _, col = cS[n]
            acc_S[n] = acc_S[n] * cute.math.exp2(s.sG[C - 1, col], fastmath=True)
        gemm_reg(s.ov, s.tidx, acc_S, rVn, t_view(s.sKb, C, K), True)
        cute.arch.sync_threads()

    @cute.jit
    def load_state(s: SimpleNamespace, acc_S: cute.Tensor):
        """The state, transposed, from h0 or zero, in float32 registers."""
        if cutlass.const_expr(has_h0):
            c = coords(s.ov, s.tidx, K, K)
            for n in cutlass.range_constexpr(cute.size(acc_S)):
                row, col = c[n]
                acc_S[n] = s.mh0[s.batch, s.head, col, row]

    @cute.jit
    def store_state(mht: cute.Tensor, mma: cute.TiledMma, tidx: Int32, batch: Int32, head: Int32,
                    acc_S: cute.Tensor):
        """The final state to global memory. It takes plain values rather than the namespace,
        whose fields the loop over chunks has rebound to values inside the loop."""
        c = mma.get_slice(tidx).partition_C(cute.make_identity_tensor((K, K)))
        for n in cutlass.range_constexpr(cute.size(acc_S)):
            row, col = c[n]
            mht[batch, head, col, row] = acc_S[n]

    def g_layout():
        return cute.make_layout((C, K), stride=(K + 4, 1))

    def t_view(x, rows, cols):
        """The (cols, rows) transpose of a (rows, cols) shared-memory tensor."""
        return cute.composition(x, cute.make_layout((cols, rows), stride=(rows, 1)))

    def ldmatrix(transpose):
        return cute.make_copy_atom(warp.LdMatrix8x8x16bOp(transpose=transpose, num_matrices=4), BFloat16)

    def operands(mma):
        """A tiled mma with its ldmatrix copies, plain and transposed."""
        return SimpleNamespace(
            mma=mma,
            copy_A=cute.make_tiled_copy_A(ldmatrix(False), mma), copy_A_t=cute.make_tiled_copy_A(ldmatrix(True), mma),
            copy_B=cute.make_tiled_copy_B(ldmatrix(False), mma), copy_B_t=cute.make_tiled_copy_B(ldmatrix(True), mma))

    @cute.kernel
    def kernel(mq: cute.Tensor, mk: cute.Tensor, mv: cute.Tensor, mg: cute.Tensor, mbeta: cute.Tensor,
               mh0: cute.Tensor, mo: cute.Tensor, mht: cute.Tensor,
               wide: cute.ComposedLayout, wide2: cute.ComposedLayout, square: cute.ComposedLayout,
               gmem_copy: cute.TiledCopy, gmem_store: cute.TiledCopy,
               mma_c: cute.TiledMma, mma_v: cute.TiledMma, SharedStorage: cutlass.Constexpr):
        tidx, _, _ = cute.arch.thread_idx()
        head, batch, _ = cute.arch.block_idx()

        storage = cutlass.memory.SmemAllocator().allocate(SharedStorage)
        sq = storage.sq.get_tensor(wide)
        sk = storage.sk.get_tensor(wide)
        sKQx = storage.sKQx.get_tensor(wide2)  # the two operands that Akk and Aqk differ in
        s = SimpleNamespace(
            tidx=tidx, group=tidx // GROUP, gtid=tidx % GROUP, batch=batch, head=head, seq=mq.shape[1],
            mq=mq, mk=mk, mv=mv, mg=mg, mbeta=mbeta, mh0=mh0, mo=mo,
            gmem_copy=gmem_copy, gmem_store=gmem_store,
            oc=operands(mma_c),  # the chunk's own products, (C, C) and (C, K), on a group of 4 warps
            ov=operands(mma_v),  # products with the state's d_v rows, a warp per 16 rows
            sq=sq, sk=sk,
            sw=cute.make_tensor(sq.iterator, wide),     # w, over q once q is no longer read
            so=cute.make_tensor(sk.iterator, wide),     # o, over k likewise
            sv=storage.sv.get_tensor(wide),             # v, then beta v
            sKQx=sKQx,
            sKx=cute.local_tile(sKQx, (C, K), (0, 0)),  # k exp(G - G_15), then beta k exp(G)
            sQx=cute.local_tile(sKQx, (C, K), (0, 1)),  # q exp(G - G_15), then q exp(G)
            sKb=storage.sKb.get_tensor(wide),           # k exp(G_15 - G), then k exp(G_last - G)
            sAqk=storage.sAqk.get_tensor(square),
            sT=storage.sT.get_tensor(square),
            # float32 and row-major. G's rows are padded by 4 floats, 16 bytes, so that
            # threads reading one column of G in 128-bit pieces read different banks.
            sG=storage.sG.get_tensor(g_layout()),  # G log2(e)
            sA=storage.sA.get_tensor(cute.make_layout((C, C), stride=(C, 1))),      # Akk
            sbeta=storage.sbeta.get_tensor(cute.make_layout(C)),
        )
        # Aqk above the diagonal is zero and nothing writes it after this
        for e in range(tidx, C * C, THREADS):
            s.sAqk[e // C, e % C] = BFloat16(0.0)
        acc_S = new_acc(s.ov, tidx, K, K)  # the state, transposed, float32

        load_state(s, acc_S)
        for chunk in range(0, cute.ceil_div(s.seq, C), 1):
            chunk_step(s, chunk, acc_S)
        store_state(mht, mma_v, tidx, batch, head, acc_S)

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
        wide2 = cute.tile_to_shape(atom64, (C, 2 * K), (0, 1))
        square = cute.tile_to_shape(atom32, (C, C), (0, 1))

        @cute.struct
        class SharedStorage:
            sq: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sk: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sv: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sKQx: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide2)], 1024]
            sKb: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sAqk: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(square)], 1024]
            sT: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(square)], 1024]
            sG: cute.struct.Align[cute.struct.MemRange[Float32, C * (K + 4)], 16]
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

        atom = warp.MmaF16BF16Op(BFloat16, Float32, (16, 8, 16))
        mma_c = cute.make_tiled_mma(atom, (2, 2, 1), permutation_mnk=(32, 32, 16))
        mma_v = cute.make_tiled_mma(atom, (WARPS, 1, 1), permutation_mnk=(K, 16, 16))

        kernel(bthd(pq), bthd(pk), bthd(pv), bthd(pg), mbeta, bhkv(ph0), bthd(po), bhkv(pht),
               wide, wide2, square, gmem_copy, gmem_store, mma_c, mma_v, SharedStorage).launch(
            grid=(heads, batch, 1), block=(THREADS, 1, 1), stream=stream)


    # The split path. With few (batch, head) pairs the fused kernel leaves most SMs idle, and
    # its time is the sequence's chunks one after another. Most of a chunk's work does not
    # involve the state: A, T, w and u. "prep" computes those for every chunk at once and
    # writes them to scratch memory; "state" then walks the chunks with only the products with
    # the state left, and splits the state's columns across CTAs, since each column of S
    # evolves on its own. The arithmetic and its roundings are the fused kernel's: u stays
    # float32 and every other scratch tensor is a bf16 operand there too.

    @cute.jit
    def prep_operands(s: SimpleNamespace):
        """Elementwise over the chunk, as split_operands and decay_operands do in the fused
        kernel: q exp(G) and k exp(G_last - G) straight to global, beta k exp(G) to sKx, and
        in place, A's off-diagonal operands. Over k: k exp(G_15 - G) in the first half and
        k exp(G - G_15) in the second; over q: zero, and q exp(G - G_15). Then k serves as
        both of the Akk block's operands, and as the second of the Aqk block's."""
        for e in range(s.tidx, C * K, THREADS):
            i, d = e // K, e % K
            qf, kf, G = s.sq[i, d].to(Float32), s.sk[i, d].to(Float32), s.sG[i, d]
            decay = cute.math.exp2(G, fastmath=True)
            s.mqx[s.batch, s.head, s.chunk, i, d] = BFloat16(qf * decay)
            s.mkb[s.batch, s.head, s.chunk, i, d] = BFloat16(kf * cute.math.exp2(s.sG[C - 1, d] - G, fastmath=True))
            s.sKx[i, d] = BFloat16(s.sbeta[i] * kf * decay)
            if i >= HALF:
                f = cute.math.exp2(G - s.sG[HALF - 1, d], fastmath=True)
                s.sk[i, d] = BFloat16(kf * f)
                s.sq[i, d] = BFloat16(qf * f)
            else:
                s.sk[i, d] = BFloat16(kf * cute.math.exp2(s.sG[HALF - 1, d] - G, fastmath=True))
                s.sq[i, d] = BFloat16(0.0)

    @cute.kernel
    def prep_kernel(mq: cute.Tensor, mk: cute.Tensor, mv: cute.Tensor, mg: cute.Tensor, mbeta: cute.Tensor,
                    mw: cute.Tensor, mqx: cute.Tensor, mkb: cute.Tensor, mu: cute.Tensor, maqk: cute.Tensor,
                    mgl: cute.Tensor,
                    wide: cute.ComposedLayout, wide2: cute.ComposedLayout, square: cute.ComposedLayout,
                    gmem_copy: cute.TiledCopy, mma_c: cute.TiledMma, mma_v: cute.TiledMma,
                    SharedStorage: cutlass.Constexpr):
        """The fused kernel's chunk step up to u, for one chunk, in under 48 KB of shared memory
        at d = 128, so that two CTAs fit on an SM: q exp(G) and k exp(G_last - G) go straight
        to global, v waits until G is no longer needed and is loaded over it, and T goes over
        k once A is done."""
        tidx, _, _ = cute.arch.thread_idx()
        chunk, head, batch = cute.arch.block_idx()

        storage = cutlass.memory.SmemAllocator().allocate(SharedStorage)
        sKQ = storage.sKQ.get_tensor(wide2)
        s = SimpleNamespace(
            tidx=tidx, group=tidx // GROUP, gtid=tidx % GROUP, batch=batch, head=head, chunk=chunk,
            seq=mq.shape[1], mq=mq, mk=mk, mv=mv, mg=mg, mbeta=mbeta, mqx=mqx, mkb=mkb, gmem_copy=gmem_copy,
            oc=operands(mma_c), ov=operands(mma_v),
            sKQx=sKQ,
            sk=cute.local_tile(sKQ, (C, K), (0, 0)),
            sq=cute.local_tile(sKQ, (C, K), (0, 1)),
            sKx=storage.sKx.get_tensor(wide),
            sAqk=storage.sAqk.get_tensor(square),
            sG=storage.sG.get_tensor(g_layout()),
            sA=storage.sA.get_tensor(cute.make_layout((C, C), stride=(C, 1))),
            sbeta=storage.sbeta.get_tensor(cute.make_layout(C)),
        )
        s.sKb = s.sk  # the second operand of off_diagonal's products
        sv = storage.sG.get_tensor(wide, dtype=BFloat16)  # v, then beta v, over G
        sT = storage.sKQ.get_tensor(square)               # T, over k
        for e in range(tidx, C * C, THREADS):
            s.sAqk[e // C, e % C] = BFloat16(0.0)
        cute.arch.sync_threads()

        load_chunk(s, chunk, False)
        diagonal(s)
        aqk_diagonal(s, THREADS - C)
        cute.arch.sync_threads()
        prep_operands(s)
        if tidx < K:
            mgl[batch, head, chunk, tidx] = s.sG[C - 1, tidx]
        cute.arch.sync_threads()

        # G is no longer read: load v over it while the tensor cores do A's off-diagonal block
        load_rows(s, chunk, mv, sv)
        cute.arch.cp_async_commit_group()
        off_diagonal(s)
        cute.arch.cp_async_wait_group(0)
        cute.arch.sync_threads()

        # T on warp 0, over k; beta v in place on the others
        s.sT = sT
        invert(s)
        if tidx >= 32:
            for e in range(tidx - 32, C * K, THREADS - 32):
                i, d = e // K, e % K
                sv[i, d] = BFloat16(s.sbeta[i] * sv[i, d].to(Float32))
        cute.arch.sync_threads()

        # w = T (beta k exp(G)), its columns split between the groups, and u^T = (beta v)^T T^T,
        # from registers to global
        KW = K // GROUPS
        acc_w = new_acc(s.oc, s.gtid, C, KW)
        gemm(s.oc, s.gtid, acc_w, sT, cute.local_tile(t_view(s.sKx, C, K), (KW, C), (s.group, 0)), False, True)
        r16 = cute.make_fragment_like(acc_w, BFloat16)
        r16.store(acc_w.load().to(BFloat16))
        cw = coords(s.oc, s.gtid, C, KW)
        for n in cutlass.range_constexpr(cute.size(acc_w)):
            row, col = cw[n]
            mw[batch, head, chunk, row, s.group * KW + col] = r16[n]
        acc_u = new_acc(s.ov, tidx, K, C)
        gemm(s.ov, tidx, acc_u, t_view(sv, C, K), sT, True, False)
        cu = coords(s.ov, tidx, K, C)
        for n in cutlass.range_constexpr(cute.size(acc_u)):
            row, col = cu[n]
            mu[batch, head, chunk, col, row] = acc_u[n]
        for e in range(tidx, C * C, THREADS):
            maqk[batch, head, chunk, e // C, e % C] = s.sAqk[e // C, e % C]

    SW = max(slice_warps, 1)
    KV = 16 * SW  # the state's columns per CTA of the state kernel
    STHREADS = 32 * SW

    def stage(sw, sQx, sKb, sAqk, i):
        """Stage i of the state kernel's buffers."""
        return SimpleNamespace(sw=sw[None, None, i], sQx=sQx[None, None, i], sKb=sKb[None, None, i],
                               sAqk=sAqk[None, None, i])

    @cute.jit
    def state_load(st: SimpleNamespace, buf: SimpleNamespace, chunk: Int32, u: cute.Tensor, dec: cute.Tensor):
        """Start loading a chunk: w, q exp(G), k exp(G_last - G) and Aqk to buf with cp.async,
        and u and exp(G_last) to registers, for each element of the thread's state and u."""
        thr, thr_a = st.gmem_copy.get_slice(st.tidx), st.aqk_copy.get_slice(st.tidx)
        b, h = st.batch, st.head
        cu, cS = coords(st.om, st.tidx, KV, C), coords(st.om, st.tidx, KV, K)
        for mx, sx in ((st.mw, buf.sw), (st.mqx, buf.sQx), (st.mkb, buf.sKb)):
            cute.copy(st.gmem_copy, thr.partition_S(mx[b, h, chunk, None, None]), thr.partition_D(sx))
        cute.copy(st.aqk_copy, thr_a.partition_S(st.maqk[b, h, chunk, None, None]), thr_a.partition_D(buf.sAqk))
        for n in cutlass.range_constexpr(cute.size(u)):
            ur, uc = cu[n]
            u[n] = st.mu[b, h, chunk, uc, st.v0 + ur]
        for n in cutlass.range_constexpr(cute.size(dec)):
            _, dc = cS[n]
            dec[n] = st.mgl[b, h, chunk, dc]

    @cute.jit
    def state_step(st: SimpleNamespace, cur: SimpleNamespace, nxt: SimpleNamespace, chunk: Int32,
                   acc_S: cute.Tensor, acc_u: cute.Tensor, dec: cute.Tensor, u_next: cute.Tensor,
                   dec_next: cute.Tensor):
        """One chunk, whose loads the previous step started into cur, acc_u and dec, while this
        one starts the next chunk's into nxt, u_next and dec_next."""
        # the last chunk loads itself again, unused, so that no branch is needed here
        state_load(st, nxt, cutlass.min(chunk + 1, st.nchunks - 1), u_next, dec_next)
        cute.arch.cp_async_commit_group()
        cute.arch.cp_async_wait_group(1)
        cute.arch.sync_threads()
        om = st.om
        cu = coords(om, st.tidx, KV, C)

        # vn^T = u^T - S^T w^T
        rS = as_operand_A(om, st.tidx, acc_S, KV, K)
        acc_wS = new_acc(om, st.tidx, KV, C)
        gemm_reg(om, st.tidx, acc_wS, rS, cur.sw, False)
        acc_u.store(acc_u.load() - acc_wS.load())
        rVn = as_operand_A(om, st.tidx, acc_u, KV, C)

        # o^T = scale (S^T (q exp(G))^T + vn^T Aqk^T), straight to global
        acc_o = new_acc(om, st.tidx, KV, C)
        gemm_reg(om, st.tidx, acc_o, rS, cur.sQx, False)
        gemm_reg(om, st.tidx, acc_o, rVn, cur.sAqk, False)
        for n in cutlass.range_constexpr(cute.size(acc_o)):
            orow, ocol = cu[n]
            if chunk * C + ocol < st.seq:
                st.mo[st.batch, chunk * C + ocol, st.head, st.v0 + orow] = (acc_o[n] * scale).to(BFloat16)

        # S'^T = S^T exp(G_last) + vn^T (k exp(G_last - G))
        for n in cutlass.range_constexpr(cute.size(acc_S)):
            acc_S[n] = acc_S[n] * cute.math.exp2(dec[n], fastmath=True)
        gemm_reg(om, st.tidx, acc_S, rVn, t_view(cur.sKb, C, K), True)
        acc_u.store(u_next.load())
        dec.store(dec_next.load())
        cute.arch.sync_threads()  # the next step loads into cur

    @cute.kernel
    def state_kernel(mw: cute.Tensor, mqx: cute.Tensor, mkb: cute.Tensor, mu: cute.Tensor, maqk: cute.Tensor,
                     mgl: cute.Tensor, mh0: cute.Tensor, mo: cute.Tensor, mht: cute.Tensor,
                     wide: cute.ComposedLayout, square: cute.ComposedLayout,
                     gmem_copy: cute.TiledCopy, aqk_copy: cute.TiledCopy, mma_s: cute.TiledMma,
                     SharedStorage: cutlass.Constexpr):
        tidx, _, _ = cute.arch.thread_idx()
        part_v, head, batch = cute.arch.block_idx()
        om = operands(mma_s)
        storage = cutlass.memory.SmemAllocator().allocate(SharedStorage)
        # two stages: the chunk being computed and the next, being loaded
        sw, sQx = storage.sw.get_tensor(wide), storage.sQx.get_tensor(wide)
        sKb, sAqk = storage.sKb.get_tensor(wide), storage.sAqk.get_tensor(square)
        st = SimpleNamespace(
            tidx=tidx, batch=batch, head=head, v0=part_v * KV, seq=mo.shape[1], nchunks=mw.shape[2],
            mw=mw, mqx=mqx, mkb=mkb, mu=mu, maqk=maqk, mgl=mgl, mo=mo,
            gmem_copy=gmem_copy, aqk_copy=aqk_copy, om=om)

        acc_S = new_acc(om, tidx, KV, K)  # columns v0 to v0 + KV of the state, transposed
        if cutlass.const_expr(has_h0):
            cH = coords(om, tidx, KV, K)
            for n in cutlass.range_constexpr(cute.size(acc_S)):
                hr, hc = cH[n]
                acc_S[n] = mh0[batch, head, hc, st.v0 + hr]
        acc_u, u_next = new_acc(om, tidx, KV, C), new_acc(om, tidx, KV, C)
        dec, dec_next = new_acc(om, tidx, KV, K), new_acc(om, tidx, KV, K)  # G_last log2(e) per state element

        state_load(st, stage(sw, sQx, sKb, sAqk, 0), Int32(0), acc_u, dec)
        cute.arch.cp_async_commit_group()
        for chunk in range(0, mw.shape[2], 1):
            state_step(st, stage(sw, sQx, sKb, sAqk, chunk % 2), stage(sw, sQx, sKb, sAqk, (chunk + 1) % 2), chunk,
                       acc_S, acc_u, dec, u_next, dec_next)

        cute.arch.cp_async_wait_group(0)  # the last step's unused load
        # the loop rebinds st's fields to values inside it, so plain values from here on
        cF = mma_s.get_slice(tidx).partition_C(cute.make_identity_tensor((KV, K)))
        for n in cutlass.range_constexpr(cute.size(acc_S)):
            fr, fc = cF[n]
            mht[batch, head, fc, part_v * KV + fr] = acc_S[n]

    def split_layouts(stages=0):
        """prep's (C, K), (C, 2K) and (C, C) layouts, or with stages, the state kernel's (C, K)
        and (C, C) with a mode for the stage."""
        atom64 = cute.make_composed_layout(cute.make_swizzle(3, 3, 3), 0, cute.make_layout((8, 64), stride=(64, 1)))
        atom32 = cute.make_composed_layout(cute.make_swizzle(2, 3, 3), 0, cute.make_layout((8, 32), stride=(32, 1)))
        if stages:
            return (cute.tile_to_shape(atom64, (C, K, stages), (0, 1, 2)),
                    cute.tile_to_shape(atom32, (C, C, stages), (0, 1, 2)))
        return (cute.tile_to_shape(atom64, (C, K), (0, 1)), cute.tile_to_shape(atom64, (C, 2 * K), (0, 1)),
                cute.tile_to_shape(atom32, (C, C), (0, 1)))

    def g2s_copy(threads):
        return cute.make_tiled_copy_tv(
            cute.make_copy_atom(cpasync.CopyG2SOp(cache_mode=cpasync.LoadCacheMode.GLOBAL), BFloat16,
                                num_bits_per_copy=128),
            cute.make_layout((threads // 8, 8), stride=(8, 1)), cute.make_layout((1, 8)))

    def aqk_g2s_copy(threads):
        """cp.async for Aqk's 32 x 32: 4 threads per row with 128 bits each, or at 256 threads,
        8 per row with 64 bits each, so that no thread is left without a copy (cached in L1:
        the L2-only mode takes 128 bits)."""
        per_row, bits = (4, 128) if threads <= 128 else (8, 64)
        mode = cpasync.LoadCacheMode.GLOBAL if bits == 128 else cpasync.LoadCacheMode.ALWAYS
        return cute.make_tiled_copy_tv(
            cute.make_copy_atom(cpasync.CopyG2SOp(cache_mode=mode), BFloat16, num_bits_per_copy=bits),
            cute.make_layout((threads // per_row, per_row), stride=(per_row, 1)), cute.make_layout((1, bits // 16)))

    def scratch_tensors(pw, pqx, pkb, pu, paqk, pgl, batch, heads, nchunks):
        def chunked(p, inner):  # (batch, heads, nchunks, *inner), contiguous
            shape = (batch, heads, nchunks) + inner
            return cute.make_tensor(p, cute.make_ordered_layout(shape, order=tuple(range(len(shape) - 1, -1, -1))))
        return (chunked(pw, (C, K)), chunked(pqx, (C, K)), chunked(pkb, (C, K)), chunked(pu, (C, K)),
                chunked(paqk, (C, C)), chunked(pgl, (K,)))

    @cute.jit
    def prep_launcher(pq: cute.Pointer, pk: cute.Pointer, pv: cute.Pointer, pg: cute.Pointer, pbeta: cute.Pointer,
                      pw: cute.Pointer, pqx: cute.Pointer, pkb: cute.Pointer, pu: cute.Pointer, paqk: cute.Pointer,
                      pgl: cute.Pointer, batch: Int32, seq: Int32, heads: Int32, nchunks: Int32,
                      stream: cuda.CUstream):
        def bthd(p):
            return cute.make_tensor(p, cute.make_ordered_layout((batch, seq, heads, K), order=(3, 2, 1, 0)))
        mbeta = cute.make_tensor(pbeta, cute.make_ordered_layout((batch, seq, heads), order=(2, 1, 0)))
        wide, wide2, square = split_layouts()

        # 47744 bytes at d = 128: two CTAs to an SM
        @cute.struct
        class SharedStorage:
            sKQ: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide2)], 1024]  # k | q, then T
            sKx: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sAqk: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(square)], 1024]
            sG: cute.struct.Align[cute.struct.MemRange[Float32, C * (K + 4)], 1024]  # G, then v
            sA: cute.struct.Align[cute.struct.MemRange[Float32, C * C], 16]
            sbeta: cute.struct.Align[cute.struct.MemRange[Float32, C], 16]

        atom = warp.MmaF16BF16Op(BFloat16, Float32, (16, 8, 16))
        mma_c = cute.make_tiled_mma(atom, (2, 2, 1), permutation_mnk=(32, 32, 16))
        mma_v = cute.make_tiled_mma(atom, (WARPS, 1, 1), permutation_mnk=(K, 16, 16))
        mw, mqx, mkb, mu, maqk, mgl = scratch_tensors(pw, pqx, pkb, pu, paqk, pgl, batch, heads, nchunks)
        prep_kernel(bthd(pq), bthd(pk), bthd(pv), bthd(pg), mbeta, mw, mqx, mkb, mu, maqk, mgl,
                    wide, wide2, square, g2s_copy(THREADS), mma_c, mma_v, SharedStorage).launch(
            grid=(nchunks, heads, batch), block=(THREADS, 1, 1), stream=stream,
            preferred_smem_carveout=100)  # all of the SM's 100 KB for shared memory

    @cute.jit
    def state_launcher(pw: cute.Pointer, pqx: cute.Pointer, pkb: cute.Pointer, pu: cute.Pointer, paqk: cute.Pointer,
                       pgl: cute.Pointer, ph0: cute.Pointer, po: cute.Pointer, pht: cute.Pointer,
                       batch: Int32, seq: Int32, heads: Int32, nchunks: Int32, stream: cuda.CUstream):
        def bhkv(p):
            return cute.make_tensor(p, cute.make_ordered_layout((batch, heads, K, K), order=(3, 2, 1, 0)))
        mo = cute.make_tensor(po, cute.make_ordered_layout((batch, seq, heads, K), order=(3, 2, 1, 0)))
        wide, square = split_layouts(stages=2)

        @cute.struct
        class SharedStorage:
            sw: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sQx: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sKb: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(wide)], 1024]
            sAqk: cute.struct.Align[cute.struct.MemRange[BFloat16, cute.cosize(square)], 1024]

        atom = warp.MmaF16BF16Op(BFloat16, Float32, (16, 8, 16))
        mma_s = cute.make_tiled_mma(atom, (SW, 1, 1), permutation_mnk=(KV, 16, 16))
        mw, mqx, mkb, mu, maqk, mgl = scratch_tensors(pw, pqx, pkb, pu, paqk, pgl, batch, heads, nchunks)
        state_kernel(mw, mqx, mkb, mu, maqk, mgl, bhkv(ph0), mo, bhkv(pht),
                     wide, square, g2s_copy(STHREADS), aqk_g2s_copy(STHREADS), mma_s, SharedStorage).launch(
            grid=(K // KV, heads, batch), block=(STHREADS, 1, 1), stream=stream)

    # any address will do: every tensor is promised 16-byte alignment, which the wrapper checks
    one = Int32(1)
    if part == "fused":
        elems = (BFloat16,) * 5 + (Float32, BFloat16, Float32)
        p = [make_ptr(e, 4096, cute.AddressSpace.gmem, assumed_align=16) for e in elems]
        return cute.compile(launcher, *p, one, one, one, cuda.CUstream(0))
    if part == "prep":
        p = [make_ptr(e, 4096, cute.AddressSpace.gmem, assumed_align=16) for e in PREP_ELEMS]
        return cute.compile(prep_launcher, *p, one, one, one, one, cuda.CUstream(0))
    p = [make_ptr(e, 4096, cute.AddressSpace.gmem, assumed_align=16) for e in STATE_ELEMS]
    return cute.compile(state_launcher, *p, one, one, one, one, cuda.CUstream(0))


# pointer types of the split path's kernels: the inputs, then w, q exp(G), k exp(G_last - G),
# u, Aqk and G_last; and those six, then h0, o and the final state
SCRATCH_ELEMS = (BFloat16, BFloat16, BFloat16, Float32, BFloat16, Float32)
PREP_ELEMS = (BFloat16,) * 5 + SCRATCH_ELEMS
STATE_ELEMS = SCRATCH_ELEMS + (Float32, BFloat16, Float32)
SPLIT_BELOW = {64: 64, 128: None}  # per head dim, the pairs below which the split path is taken; None: any
SPLIT_SCRATCH_LIMIT = 2**31  # bytes of scratch memory above which the fused kernel is taken instead
SMS = 36  # the RTX 5060 Ti's SMs


def kda_fwd_builder(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, g: torch.Tensor, beta: torch.Tensor,
                    h0: torch.Tensor | None = None, split: bool | None = None) -> Callable:
    """The kernel for these shapes. q, k, v and g are bf16 (batch, seq, heads, dim), beta bf16
    (batch, seq, heads), h0 float32 (batch, heads, dim, dim) or None, all contiguous, with
    d_k = d_v = dim, 64 or 128, and g <= 0 (the gate in log space). Returns fn(q, k, v, g, beta, h0=None, *, out), which writes o
    and the final state to out = (o, ht), o bf16 like v and ht float32 like h0.

    With fewer than SPLIT_BELOW[dim] (batch, head) pairs and at most SPLIT_SCRATCH_LIMIT bytes
    of scratch, or with split=True, it takes the split path: two kernels and scratch memory of
    about (10 d + 64) bytes per token and head, allocated here (split_scratch_bytes)."""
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
    if split is None:
        below = SPLIT_BELOW[dim]
        split = ((below is None or batch * heads < below)
                 and split_scratch_bytes(batch, seq, heads, dim) <= SPLIT_SCRATCH_LIMIT)
    if split:
        return split_builder(shapes, has_h0, q.device)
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


def split_scratch_bytes(batch: int, seq: int, heads: int, dim: int) -> int:
    """The split path's scratch memory: per chunk and head, w, q exp(G) and k exp(G_last - G)
    in bf16, u in float32, Aqk in bf16 and G_last in float32, as split_builder allocates."""
    per_chunk = 3 * C * dim * 2 + C * dim * 4 + C * C * 2 + dim * 4
    return batch * heads * -(-seq // C) * per_chunk


def split_builder(shapes, has_h0: bool, device) -> Callable:
    """kda_fwd_builder's split path: "prep" over every chunk at once, then "state" over slices
    of the state's columns: as many slices as keep every CTA in one wave, one per SM, since
    the state kernel's two stages of shared memory leave room for only one CTA per SM. On the
    card, 64 one-warp CTAs took twice as long as 32."""
    batch, seq, heads, dim = shapes[0]
    nchunks = -(-seq // C)
    slices = 1
    while slices < dim // 16 and batch * heads * slices * 2 <= SMS:
        slices *= 2
    prep = compile_kernel(dim, has_h0, "prep")
    state = compile_kernel(dim, has_h0, "state", dim // 16 // slices)
    lead = (batch, heads, nchunks)
    scratch = (torch.empty(lead + (C, dim), dtype=torch.bfloat16, device=device),  # w
               torch.empty(lead + (C, dim), dtype=torch.bfloat16, device=device),  # q exp(G)
               torch.empty(lead + (C, dim), dtype=torch.bfloat16, device=device),  # k exp(G_last - G)
               torch.empty(lead + (C, dim), dtype=torch.float32, device=device),   # u
               torch.empty(lead + (C, C), dtype=torch.bfloat16, device=device),    # Aqk
               torch.empty(lead + (dim,), dtype=torch.float32, device=device))     # G_last log2(e)
    state_shape = (batch, heads, dim, dim)

    def ptrs(tensors, elems):
        for t in tensors:
            assert t.is_contiguous() and t.data_ptr() % 16 == 0
        return [make_ptr(e, t.data_ptr(), cute.AddressSpace.gmem, assumed_align=16) for t, e in zip(tensors, elems)]

    def split_wrapper(q, k, v, g, beta, h0=None, *, out):
        assert tuple(t.shape for t in (q, k, v, g, beta)) == shapes and (h0 is not None) == has_h0
        assert all(t.dtype == torch.bfloat16 for t in (q, k, v, g, beta))
        o, ht = out
        assert o.shape == v.shape and o.dtype == torch.bfloat16
        assert ht.shape == state_shape and ht.dtype == torch.float32
        if has_h0:
            assert h0.shape == state_shape and h0.dtype == torch.float32
        stream = cuda.CUstream(torch.cuda.current_stream().cuda_stream)
        run_prep(q, k, v, g, beta, stream)
        run_state(h0 if has_h0 else ht, o, ht, stream)
        return out

    def run_prep(q, k, v, g, beta, stream):
        prep(*ptrs((q, k, v, g, beta) + scratch, PREP_ELEMS), batch, seq, heads, nchunks, stream)

    def run_state(h0, o, ht, stream):
        state(*ptrs(scratch + (h0, o, ht), STATE_ELEMS), batch, seq, heads, nchunks, stream)

    split_wrapper.parts = run_prep, run_state  # for timing each kernel alone (tools/kda_split_bench.py)
    return split_wrapper
