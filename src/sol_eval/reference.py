"""The achievable reference each perf case is compared with, next to the theoretical
ceilings in measure.py: a microbenchmark that does the op's matmul FLOPs and moves its
bytes at once, on every SM, with nothing else in the way. MMA warps issue the bf16 mma.sync
that sets the compute ceiling, from registers. Load/store warps read the op's input bytes
and write its output bytes, once each and contiguous, with 16-byte loads and stores, the
loads and stores mixed in each loop step as an elementwise kernel mixes them. The
work is cut into rounds with a barrier between them, so the bytes stream in the background
at the rate the FLOPs set, or the other way round, and the card runs both at once at the
clocks and power that brings. It leaves out what a real kernel must also pay, such as
feeding the tensor cores through shared memory, so it is an upper bound a kernel need not
reach, tighter than the ceiling. On memory-bound ops it is a little short of one: on sm120
the elementwise and softmax kernels ran up to 1.6% faster."""

from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32, Uint32
from cutlass.cute.nvgpu import warp
from cutlass.cute.runtime import make_ptr

from sol_eval.measure import measure

M, N, K = 32, 32, 16  # one MMA warp's tile per gemm call: 2 x 4 independent mma.sync
FLOPS_PER_CALL = 2 * M * N * K
MMA_WARPS = 4  # one per SM sub-partition, each with 8 independent mma.sync in flight
MEM_WARPS = 20
THREADS = 32 * (MMA_WARPS + MEM_WARPS)
VECTOR = 4  # Uint32 per 16-byte load or store, the widest there is
UNROLL = 8  # loads in flight per memory thread
ROUNDS = 64


@lru_cache(maxsize=None)
def compile_reference():
    @cute.kernel
    def kernel(mSrc: cute.Tensor, mDst: cute.Tensor, mA: cute.Tensor, mB: cute.Tensor, mC: cute.Tensor,
               calls: Int32, reads: Int32, writes: Int32, n_read: Int32, n_write: Int32,
               tiled_mma: cute.TiledMma):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        blocks, _, _ = cute.arch.grid_dim()
        warp_idx = cute.arch.make_warp_uniform(cute.arch.warp_idx())
        if warp_idx < MMA_WARPS:
            thr = tiled_mma.get_slice(tidx % 32)
            rA = thr.make_fragment_A(thr.partition_A(mA))
            rB = thr.make_fragment_B(thr.partition_B(mB))
            cute.autovec_copy(thr.partition_A(mA), rA)
            cute.autovec_copy(thr.partition_B(mB), rB)
            acc = cute.make_rmem_tensor(thr.partition_shape_C((M, N)), Float32)
            acc.fill(0.0)
            for _ in range(0, ROUNDS, 1):
                for _ in range(0, calls, 1):
                    cute.gemm(tiled_mma, acc, rA, rB, acc)
                cute.arch.barrier()
            # every MMA warp stores to the same place: the store only keeps the loop from being removed
            cute.autovec_copy(acc, thr.partition_C(mC))
        else:
            load = cute.make_copy_atom(cute.nvgpu.CopyG2ROp(), Uint32, num_bits_per_copy=128)
            store = cute.make_copy_atom(cute.nvgpu.CopyR2GOp(), Uint32, num_bits_per_copy=128)
            m = bidx * (32 * MEM_WARPS) + tidx - 32 * MMA_WARPS
            stride = blocks * (32 * MEM_WARPS)
            acc = cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32)
            acc.fill(0)
            regs = [cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32) for _ in range(UNROLL)]
            for rnd in range(0, ROUNDS, 1):
                # this round's share of the vectors, read and folded into acc with XOR so no
                # read can be dropped, and written
                r0, w0 = rnd * reads, rnd * writes
                r_end = cutlass.min(r0 + reads, n_read)
                w_end = cutlass.min(w0 + writes, n_write)
                for base in range(m, cutlass.max(r_end - r0, w_end - w0), stride * UNROLL):
                    # The loads go out unconditionally, so none waits on another: a step past
                    # the round's reads loads the thread's first vector of the round again,
                    # from its L1. Then the stores, of acc from earlier steps, so no store
                    # waits on a load in flight. Then the fold.
                    own = cutlass.max(cutlass.min(r0 + m, r_end - 1), 0)
                    for u in cutlass.range_constexpr(UNROLL):
                        j = r0 + base + u * stride
                        cute.copy(load, mSrc[None, Int32(cutlass.select_(j < r_end, j, own))], regs[u])
                    for u in cutlass.range_constexpr(UNROLL):
                        if w0 + base + u * stride < w_end:
                            cute.copy(store, acc, mDst[None, w0 + base + u * stride])
                    for u in cutlass.range_constexpr(UNROLL):
                        acc.store(acc.load() ^ regs[u].load())
                cute.arch.barrier()

    @cute.jit
    def launcher(pSrc: cute.Pointer, pDst: cute.Pointer, pA: cute.Pointer, pB: cute.Pointer, pC: cute.Pointer,
                 calls: Int32, reads: Int32, writes: Int32, n_read: Int32, n_write: Int32, blocks: Int32,
                 stream: cuda.CUstream):
        mSrc = cute.make_tensor(pSrc, cute.make_layout((VECTOR, n_read), stride=(1, VECTOR)))
        mDst = cute.make_tensor(pDst, cute.make_layout((VECTOR, n_write), stride=(1, VECTOR)))
        mA = cute.make_tensor(pA, cute.make_layout((M, K), stride=(K, 1)))
        mB = cute.make_tensor(pB, cute.make_layout((N, K), stride=(K, 1)))
        mC = cute.make_tensor(pC, cute.make_layout((M, N), stride=(N, 1)))
        tiled_mma = cute.make_tiled_mma(warp.MmaF16BF16Op(cutlass.BFloat16, Float32, (16, 8, 16)), (1, 1, 1))
        kernel(mSrc, mDst, mA, mB, mC, calls, reads, writes, n_read, n_write, tiled_mma).launch(
            grid=(blocks, 1, 1), block=(THREADS, 1, 1), stream=stream)

    p16 = make_ptr(Uint32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    pb = make_ptr(cutlass.BFloat16, 4096, cute.AddressSpace.gmem, assumed_align=16)
    pf = make_ptr(Float32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    one = Int32(1)
    return cute.compile(launcher, p16, p16, pb, pb, pf, one, one, one, one, one, one, cuda.CUstream(0))


@lru_cache(maxsize=None)
def reference(flops: float, read_bytes: int, write_bytes: int) -> dict:
    """Time of the microbenchmark for these FLOPs and bytes, in microseconds, the clocks it
    ran at, and the FLOPs and bytes it did: FLOPs rounded up to whole gemm calls, bytes down
    to whole 16-byte vectors. Cached, since many ops have the same counts."""
    compiled = compile_reference()
    blocks = torch.cuda.get_device_properties(torch.cuda.current_device()).multi_processor_count
    per_round = blocks * MMA_WARPS * ROUNDS
    calls = -(-int(flops) // (FLOPS_PER_CALL * per_round))  # per MMA warp per round
    n_read, n_write = read_bytes // 16, write_bytes // 16
    reads, writes = -(-n_read // ROUNDS), -(-n_write // ROUNDS)  # vectors per round
    src = torch.zeros(max(n_read, 1) * VECTOR, dtype=torch.int32, device="cuda")
    dst = torch.empty(max(n_write, 1) * VECTOR, dtype=torch.int32, device="cuda")
    a, b = (torch.randn(r, K, device="cuda").bfloat16() for r in (M, N))
    c = torch.empty(M, N, device="cuda")

    def fn(src, a, b, c, *, out):
        ptrs = [make_ptr(e, x.data_ptr(), cute.AddressSpace.gmem, assumed_align=16)
                for e, x in ((Uint32, src), (Uint32, out), (cutlass.BFloat16, a), (cutlass.BFloat16, b), (Float32, c))]
        compiled(*ptrs, Int32(calls), Int32(reads), Int32(writes), Int32(n_read), Int32(n_write), Int32(blocks),
                 cuda.CUstream(torch.cuda.current_stream().cuda_stream))

    us, clocks = measure(fn, (src, a, b, c), dst)
    return {"us": us, "sm_mhz": clocks.sm_mhz, "mem_mhz": clocks.mem_mhz,
            "flops": calls * per_round * FLOPS_PER_CALL, "bytes": 16 * (n_read + n_write)}
