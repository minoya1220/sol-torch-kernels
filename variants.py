# One-off card script for PR 17, not for main.
# 1. Every perf case through run_performance, printing the kernel's and the reference's
#    times and SM and memory clocks, so ref against SoL can be read per case.
# 2. On the memory-bound cases, four versions of the reference's memory side, each as its
#    time over the kernel's (ref; above 1 means the kernel beat it):
#    p20 the current one (20 memory warps, reads then writes each round, 4 loads in flight),
#    i20 interleaved (each loop step loads 8 vectors, stores, then folds), p28 and i28 with
#    28 memory warps (1024 threads per block).
from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32, Uint32
from cutlass.cute.nvgpu import warp
from cutlass.cute.runtime import make_ptr

from sol_eval.measure import ceiling_gbps, ceiling_tflops, measure, peak_flops_per_sm_clock
from sol_eval.ops import OPS
from sol_eval.reference import FLOPS_PER_CALL, MMA_WARPS, ROUNDS, VECTOR, M, N, K
from sol_eval.run import make_inputs, run_performance

UNROLL = 8


@lru_cache(maxsize=None)
def compile_variant(mem_warps: int, interleave: bool):
    threads = 32 * (MMA_WARPS + mem_warps)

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
            cute.autovec_copy(acc, thr.partition_C(mC))
        else:
            load = cute.make_copy_atom(cute.nvgpu.CopyG2ROp(), Uint32, num_bits_per_copy=128)
            store = cute.make_copy_atom(cute.nvgpu.CopyR2GOp(), Uint32, num_bits_per_copy=128)
            m = bidx * (32 * mem_warps) + tidx - 32 * MMA_WARPS
            stride = blocks * (32 * mem_warps)
            acc = cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32)
            acc.fill(0)
            if cutlass.const_expr(interleave):
                regs = [cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32) for _ in range(UNROLL)]
                for rnd in range(0, ROUNDS, 1):
                    r0, w0 = rnd * reads, rnd * writes
                    r_end = cutlass.min(r0 + reads, n_read)
                    w_end = cutlass.min(w0 + writes, n_write)
                    for base in range(m, cutlass.max(r_end - r0, w_end - w0), stride * UNROLL):
                        # All 8 loads go out unconditionally, so none waits on another: a
                        # step past this round's reads loads the thread's own first vector of
                        # the round again, which its L1 serves. Then the stores, of the acc
                        # from earlier steps, so no store waits on a load in flight. Then the fold.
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
            else:
                r = cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32)
                for rnd in range(0, ROUNDS, 1):
                    start = rnd * reads
                    for j in cutlass.range(start + m, cutlass.min(start + reads, n_read), stride, unroll=4):
                        cute.copy(load, mSrc[None, j], r)
                        acc.store(acc.load() ^ r.load())
                    start = rnd * writes
                    for i in cutlass.range(start + m, cutlass.min(start + writes, n_write), stride, unroll=4):
                        cute.copy(store, acc, mDst[None, i])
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
            grid=(blocks, 1, 1), block=(threads, 1, 1), stream=stream)

    p16 = make_ptr(Uint32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    pb = make_ptr(cutlass.BFloat16, 4096, cute.AddressSpace.gmem, assumed_align=16)
    pf = make_ptr(Float32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    one = Int32(1)
    return cute.compile(launcher, p16, p16, pb, pb, pf, one, one, one, one, one, one, cuda.CUstream(0))


@lru_cache(maxsize=None)  # most ops share byte counts
def time_variant(mem_warps, interleave, read_bytes, write_bytes):
    compiled = compile_variant(mem_warps, interleave)
    blocks = torch.cuda.get_device_properties(torch.cuda.current_device()).multi_processor_count
    n_read, n_write = read_bytes // 16, write_bytes // 16
    reads, writes = -(-n_read // ROUNDS), -(-n_write // ROUNDS)
    src = torch.zeros(max(n_read, 1) * VECTOR, dtype=torch.int32, device="cuda")
    dst = torch.empty(max(n_write, 1) * VECTOR, dtype=torch.int32, device="cuda")
    a, b = (torch.randn(r, K, device="cuda").bfloat16() for r in (M, N))
    c = torch.empty(M, N, device="cuda")

    def fn(src, a, b, c, *, out):
        ptrs = [make_ptr(e, x.data_ptr(), cute.AddressSpace.gmem, assumed_align=16)
                for e, x in ((Uint32, src), (Uint32, out), (cutlass.BFloat16, a), (cutlass.BFloat16, b), (Float32, c))]
        compiled(*ptrs, Int32(0), Int32(reads), Int32(writes), Int32(n_read), Int32(n_write), Int32(blocks),
                 cuda.CUstream(torch.cuda.current_stream().cuda_stream))

    return measure(fn, (src, a, b, c), dst)


VARIANTS = (("p20", 20, False), ("i20", 20, True), ("p28", 28, False), ("i28", 28, True))
if __name__ == "__main__":
    rate, _ = peak_flops_per_sm_clock()
    peaks = {"flops_per_sm_clock": rate}
    print(f"mma rate {rate:.1f} FLOP/SM/clock")
    print("op case | kernel us sm/mem | ref us sm/mem | sol ref" + "".join(f" {v[0]}" for v in VARIANTS))
    for name, op in OPS.items():
        for case in op.perf_cases:
            res = run_performance(op, op.build, case, peaks)
            if not res["passed"]:
                print(name, case, "FAILED", res["failure"])
                continue
            ref = res["reference"]
            line = (f"{name} {case} | {res['us']:.1f} {res['sm_mhz']:.0f}/{res['mem_mhz']:.0f} | "
                    f"{ref['us']:.1f} {ref['sm_mhz']:.0f}/{ref['mem_mhz']:.0f} | {res['sol']:.3f} {res['ref_sol']:.3f}")
            if op.flops:
                # the ceiling's time at the reference's own SM clock, over the reference's time
                flops = op.flops(*make_inputs(op, case), **op.options(case))
                at_ref = flops / ceiling_tflops(rate, ref["sm_mhz"]) / 1e6
                line += f" | ref at its clock {at_ref / ref['us']:.3f} of ceiling"
            else:
                inputs = make_inputs(op, case)
                reads, writes = sum(x.nbytes for x in inputs), op.make_out(*inputs).nbytes
                del inputs
                for label, warps, inter in VARIANTS:
                    us, clocks = time_variant(warps, inter, reads, writes)
                    line += f" {us / res['us']:.3f}"
                line += f" | ceiling {ceiling_gbps(res['mem_mhz']):.1f} GB/s"
            print(line, flush=True)
