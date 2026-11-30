# One-off card script for PR 17, not for main. On every memory-bound perf case, the time of
# four versions of the reference's memory side over the kernel's (above 1: the kernel beat it):
#   p20  the current one: 20 memory warps, each round all reads then all writes
#   i20  interleaved: each loop step issues 8 loads, then stores, then folds
#   s20  i20 with one read region per input tensor, each the size of that input, read at
#        the same position in one step as the kernels do; a small broadcast input is read
#        again from cache at every position, as the kernels read it
#   o20  i20 in a single round, since a case with no FLOPs has nothing to pace
from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Float32, Int32, Uint32
from cutlass.cute.nvgpu import warp
from cutlass.cute.runtime import make_ptr

from sol_eval.measure import ceiling_gbps, measure
from sol_eval.ops import OPS
from sol_eval.reference import MMA_WARPS, ROUNDS, VECTOR, M, N, K
from sol_eval.run import make_inputs, run_performance

UNROLL = 8
MEM_WARPS = 20
BROADCAST = 64  # an input with fewer than 1/64 as many vectors as the largest tensor is a broadcast


@lru_cache(maxsize=None)
def compile_variant(mem_warps: int, interleave: bool, rounds: int = ROUNDS):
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
            for _ in range(0, rounds, 1):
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
                for rnd in range(0, rounds, 1):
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
                for rnd in range(0, rounds, 1):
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
def time_variant(mem_warps, interleave, read_bytes, write_bytes, rounds=ROUNDS):
    compiled = compile_variant(mem_warps, interleave, rounds)
    blocks = torch.cuda.get_device_properties(torch.cuda.current_device()).multi_processor_count
    n_read, n_write = read_bytes // 16, write_bytes // 16
    reads, writes = -(-n_read // rounds), -(-n_write // rounds)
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



def vector(size, step, k, p):
    """The vector of region k at position p, and whether position p reads it."""
    streamed = step[k] > 0
    s = cutlass.max(step[k], 1)
    idx = cutlass.min(Int32(cutlass.select_(streamed, p // s, p % size[k])), size[k] - 1)
    hit = cutlass.Boolean(cutlass.select_(streamed, p % s == 0, cutlass.Boolean(True)))
    return idx, hit


@lru_cache(maxsize=None)
def compile_split(n_in: int):
    """i20 with n_in read regions. Region k holds size[k] vectors from off[k] in src. A step
    covers positions p; a streamed region reads vector p // step[k] at positions where
    p % step[k] == 0 (step 2 for a bool input beside bf16 ones), a broadcast region (step 0)
    reads p % size[k] at every position. The output is region n_in, written the same way."""
    threads = 32 * (MMA_WARPS + MEM_WARPS)
    u_steps = max(1, UNROLL // n_in)

    @cute.kernel
    def kernel(mSrc: cute.Tensor, mDst: cute.Tensor, per: Int32, n_pos: Int32,
               off: tuple, size: tuple, step: tuple):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        blocks, _, _ = cute.arch.grid_dim()
        warp_idx = cute.arch.make_warp_uniform(cute.arch.warp_idx())
        if warp_idx < MMA_WARPS:
            for _ in range(0, ROUNDS, 1):
                cute.arch.barrier()
        else:
            load = cute.make_copy_atom(cute.nvgpu.CopyG2ROp(), Uint32, num_bits_per_copy=128)
            store = cute.make_copy_atom(cute.nvgpu.CopyR2GOp(), Uint32, num_bits_per_copy=128)
            m = bidx * (32 * MEM_WARPS) + tidx - 32 * MMA_WARPS
            stride = blocks * (32 * MEM_WARPS)
            acc = cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32)
            acc.fill(0)
            regs = [cute.make_rmem_tensor(cute.make_layout(VECTOR), Uint32) for _ in range(u_steps * n_in)]

            for rnd in range(0, ROUNDS, 1):
                p0 = rnd * per
                p_end = cutlass.min(p0 + per, n_pos)
                own = cutlass.max(cutlass.min(p0 + m, p_end - 1), 0)
                for base in range(m, p_end - p0, stride * u_steps):
                    for k in cutlass.range_constexpr(n_in):
                        for u in cutlass.range_constexpr(u_steps):
                            p = p0 + base + u * stride
                            idx, hit = vector(size, step, k, Int32(cutlass.select_(p < p_end, p, own)))
                            own_idx, _ = vector(size, step, k, own)
                            j = off[k] + Int32(cutlass.select_(hit, idx, own_idx))
                            cute.copy(load, mSrc[None, j], regs[k * u_steps + u])
                    for u in cutlass.range_constexpr(u_steps):
                        p = p0 + base + u * stride
                        idx, hit = vector(size, step, n_in, p)
                        if (p < p_end) & hit:
                            cute.copy(store, acc, mDst[None, idx])
                    for r in cutlass.range_constexpr(u_steps * n_in):
                        acc.store(acc.load() ^ regs[r].load())
                cute.arch.barrier()

    @cute.jit
    def launcher(pSrc: cute.Pointer, pDst: cute.Pointer, n_src: Int32, n_dst: Int32, per: Int32, n_pos: Int32,
                 off: tuple, size: tuple, step: tuple, blocks: Int32, stream: cuda.CUstream):
        mSrc = cute.make_tensor(pSrc, cute.make_layout((VECTOR, n_src), stride=(1, VECTOR)))
        mDst = cute.make_tensor(pDst, cute.make_layout((VECTOR, n_dst), stride=(1, VECTOR)))
        kernel(mSrc, mDst, per, n_pos, off, size, step).launch(grid=(blocks, 1, 1), block=(threads, 1, 1), stream=stream)

    p16 = make_ptr(Uint32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    one = Int32(1)
    return cute.compile(launcher, p16, p16, one, one, one, one, (one,) * n_in, (one,) * (n_in + 1),
                        (one,) * (n_in + 1), one, cuda.CUstream(0))


@lru_cache(maxsize=None)
def time_split(in_bytes: tuple, out_bytes: int):
    sizes = [max(b // 16, 1) for b in in_bytes] + [max(out_bytes // 16, 1)]
    n_pos = max(sizes)
    steps = [0 if s * BROADCAST < n_pos else max(1, n_pos // s) for s in sizes]
    offs = [sum(sizes[:k]) for k in range(len(in_bytes))]
    compiled = compile_split(len(in_bytes))
    blocks = torch.cuda.get_device_properties(torch.cuda.current_device()).multi_processor_count
    src = torch.zeros(sum(sizes[:-1]) * VECTOR, dtype=torch.int32, device="cuda")
    dst = torch.empty(sizes[-1] * VECTOR, dtype=torch.int32, device="cuda")
    per = -(-n_pos // ROUNDS)
    i32 = lambda xs: tuple(Int32(x) for x in xs)

    def fn(src, *, out):
        ptrs = [make_ptr(Uint32, x.data_ptr(), cute.AddressSpace.gmem, assumed_align=16) for x in (src, out)]
        compiled(*ptrs, Int32(sum(sizes[:-1])), Int32(sizes[-1]), Int32(per), Int32(n_pos),
                 i32(offs), i32(sizes), i32(steps), Int32(blocks), cuda.CUstream(torch.cuda.current_stream().cuda_stream))

    return measure(fn, (src,), dst)


if __name__ == "__main__":
    labels = ("p20", "i20", "s20", "o20")
    print("op case | kernel us sm/mem | ref us | sol ref | " + " ".join(labels))
    for name, op in OPS.items():
        if op.flops:
            continue
        for case in op.perf_cases:
            res = run_performance(op, op.build, case, {})
            if not res["passed"]:
                print(name, case, "FAILED", res["failure"])
                continue
            inputs = make_inputs(op, case)
            in_bytes, out_bytes = tuple(x.nbytes for x in inputs), op.make_out(*inputs).nbytes
            del inputs
            reads = sum(in_bytes)
            times = (time_variant(MEM_WARPS, False, reads, out_bytes)[0],
                     time_variant(MEM_WARPS, True, reads, out_bytes)[0],
                     time_split(in_bytes, out_bytes)[0],
                     time_variant(MEM_WARPS, True, reads, out_bytes, rounds=1)[0])
            print(f"{name} {case} | {res['us']:.1f} {res['sm_mhz']:.0f}/{res['mem_mhz']:.0f} | "
                  f"{res['reference']['us']:.1f} | {res['sol']:.3f} {res['ref_sol']:.3f} | "
                  + " ".join(f"{t / res['us']:.3f}" for t in times)
                  + f" | ceiling {ceiling_gbps(res['mem_mhz']):.1f} GB/s", flush=True)
