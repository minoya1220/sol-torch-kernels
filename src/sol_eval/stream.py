"""The measured bandwidth ceiling for an op: a kernel that only moves bytes, reading and
writing in the op's ratio, with the reads and writes interleaved as an op interleaves them.

DRAM loses time turning the bus around between reads and writes, so a stream that only
reads runs faster than a copy. An op is compared against a stream with its own ratio: a
reduction, which reads N bytes and writes almost nothing, against a read-only stream, and
softmax's backward, which reads two tensors and writes one, against a 2:1 stream.

This is harness code, not a kernel under test, so the ceiling never runs impl code.
"""

from functools import lru_cache

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Int32
from cutlass.cute.runtime import make_ptr

from sol_eval.measure import L2_BUFFER_SIZE, measure

THREADS = 256
UNROLL = 4  # 16-byte vectors per thread per step, so that each thread has 4 loads in flight
WORDS = 4  # Int32 words in one 16-byte vector
SINK = 0x5EED  # the xor of every word read is stored only if it equals this, which keeps the loads


@lru_cache(maxsize=None)
def compile_stream():
    """One kernel for every ratio. Each thread runs `steps` steps; a step reads UNROLL vectors,
    writes UNROLL vectors, or both. The reads and writes are spread evenly over the steps, in
    the same order in every thread, and each read or write covers a contiguous span of the
    grid, so every access is coalesced."""

    @cute.kernel
    def kernel(src: cute.Pointer, dst: cute.Pointer, reads: Int32, writes: Int32, steps: Int32,
               n_threads: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        t = bidx * THREADS + tidx
        acc = cute.make_rmem_tensor(cute.make_layout(WORDS), Int32)
        for k in cutlass.range_constexpr(WORDS):
            acc[k] = Int32(0)
        due_r, due_w = Int32(0), Int32(0)  # Bresenham counters: `reads` reads in `steps` steps
        done_r, done_w = Int32(0), Int32(0)
        for _ in range(steps):
            due_r += reads
            if due_r >= steps:
                due_r -= steps
                regs = []
                for u in cutlass.range_constexpr(UNROLL):
                    r = cute.make_rmem_tensor(cute.make_layout(WORDS), Int32)
                    p = src + ((done_r * UNROLL + u) * n_threads + t) * WORDS
                    cute.autovec_copy(cute.make_tensor(p.align(16), cute.make_layout(WORDS)), r)
                    regs.append(r)
                for u in cutlass.range_constexpr(UNROLL):
                    for k in cutlass.range_constexpr(WORDS):
                        acc[k] = acc[k] ^ regs[u][k]
                done_r += 1
            due_w += writes
            if due_w >= steps:
                due_w -= steps
                for u in cutlass.range_constexpr(UNROLL):
                    p = dst + ((done_w * UNROLL + u) * n_threads + t) * WORDS
                    cute.autovec_copy(acc, cute.make_tensor(p.align(16), cute.make_layout(WORDS)))
                done_w += 1
        x = acc[0] ^ acc[1] ^ acc[2] ^ acc[3]
        if x == SINK:
            sink = cute.make_tensor(dst + t * WORDS, cute.make_layout(1))
            sink[0] = x

    @cute.jit
    def launcher(src: cute.Pointer, dst: cute.Pointer, reads: Int32, writes: Int32, steps: Int32,
                 n_threads: Int32, stream: cuda.CUstream):
        kernel(src, dst, reads, writes, steps, n_threads).launch(
            grid=((n_threads + THREADS - 1) // THREADS, 1, 1), block=(THREADS, 1, 1), stream=stream)

    p = make_ptr(Int32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    one = Int32(1)
    return cute.compile(launcher, p, p, one, one, one, one, cuda.CUstream(0))


def stream_shape(read_bytes: int, write_bytes: int, n_threads: int) -> tuple[int, int, int]:
    """Steps that read and steps that write, and the step count, for a stream of about 1 GiB
    in the ratio read_bytes : write_bytes. One step of the whole grid moves n_threads × UNROLL
    vectors, so the ratio is kept to the nearest step."""
    total = max(1, L2_BUFFER_SIZE // (n_threads * UNROLL * 16))
    reads = round(total * read_bytes / (read_bytes + write_bytes))
    return reads, total - reads, max(reads, total - reads)


@lru_cache(maxsize=None)
def _stream_gbps(reads: int, writes: int) -> float:
    props = torch.cuda.get_device_properties()
    n_threads = props.multi_processor_count * props.max_threads_per_multi_processor  # one full wave
    steps = max(reads, writes)
    words = n_threads * UNROLL * WORDS
    # a read-only stream still needs a dst for its sink, and a write-only one a src
    src = torch.empty(max(reads, 1) * words, dtype=torch.int32, device="cuda")
    dst = torch.empty(max(writes, 1) * words, dtype=torch.int32, device="cuda")
    compiled = compile_stream()

    def launch(s, *, out):
        compiled(make_ptr(Int32, s.data_ptr(), cute.AddressSpace.gmem, assumed_align=16),
                 make_ptr(Int32, out.data_ptr(), cute.AddressSpace.gmem, assumed_align=16),
                 reads, writes, steps, n_threads, cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    us = measure(launch, (src,), dst)
    return (reads + writes) * words * 4 / us / 1e3


def stream_bandwidth(read_bytes: int, write_bytes: int) -> float:
    """GB/s of the stream kernel in the ratio read_bytes : write_bytes, timed as a kernel is."""
    props = torch.cuda.get_device_properties()
    n_threads = props.multi_processor_count * props.max_threads_per_multi_processor
    reads, writes, _ = stream_shape(read_bytes, write_bytes, n_threads)
    return _stream_gbps(reads, writes)
