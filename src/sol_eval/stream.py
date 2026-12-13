"""The measured bandwidth reference for an op: a kernel that only moves bytes, reading and
writing in the op's ratio, with the reads and writes interleaved as an op interleaves them.

DRAM loses time turning the bus around between reads and writes, so a stream that only
reads runs faster than a copy. An op is compared against a stream with its own ratio: a
reduction, which reads N bytes and writes almost nothing, against a read-only stream, and
softmax's backward, which reads two tensors and writes one, against a 2:1 stream.

This is harness code, not a kernel under test, so the reference never runs impl code.
It is a reference, not a ceiling: an op above 1.00 of it beat the reference, nothing more.
"""

from functools import lru_cache
from statistics import median

import cuda.bindings.driver as cuda
import cutlass
import cutlass.cute as cute
import torch
from cutlass import Int32
from cutlass.cute.runtime import make_ptr

from sol_eval.measure import L2_BUFFER_SIZE, measure, measure_times

THREADS = 256
UNROLL = 8  # 16-byte vectors per thread per step, so that each thread has 8 loads in flight
WORDS = 4  # Int32 words in one 16-byte vector
STEP_BYTES = THREADS * UNROLL * WORDS * 4  # what one block moves in one step: 32 KiB
# steps per block, each timed; the reference is the fastest. Long blocks give a 1:1 stream only
# about 5 waves of blocks on a 36-SM card, so its last wave runs part empty: at 16 steps the
# stream lost 1% to torch's copy and 0.6% to its add, while the read-only stream, at 9.5 waves,
# beat torch's sum. Shorter blocks leave a smaller tail; torch's own grids are made of small blocks.
BLOCK_STEPS = (1, 2, 4, 16)
SINK = 0x5EED  # the xor of every word read is stored only if it equals this, which keeps the loads


@lru_cache(maxsize=None)
def compile_stream(block_steps: int):
    """One kernel for every ratio. The stream is `steps` steps long; `reads` of them read a
    block's STEP_BYTES and `writes` of them write it, spread evenly over the steps (one
    Bresenham counter each). Block b runs steps b * block_steps onward, and the n-th read of
    the whole stream reads the n-th STEP_BYTES of src, so every access is coalesced and each
    block's reads and writes are contiguous."""

    @cute.kernel
    def kernel(src: cute.Pointer, dst: cute.Pointer, reads: Int32, writes: Int32, steps: Int32):
        tidx, _, _ = cute.arch.thread_idx()
        bidx, _, _ = cute.arch.block_idx()
        first = bidx * block_steps
        # where the Bresenham counters stand at this block's first step: steps * reads < 2^31
        due_r, done_r = (first * reads) % steps, (first * reads) // steps
        due_w, done_w = (first * writes) % steps, (first * writes) // steps
        acc = cute.make_rmem_tensor(cute.make_layout(WORDS), Int32)
        for k in cutlass.range_constexpr(WORDS):
            acc[k] = Int32(0)
        for j in range(block_steps):
            if first + j < steps:
                due_r += reads
                if due_r >= steps:
                    due_r -= steps
                    regs = []
                    for u in cutlass.range_constexpr(UNROLL):
                        r = cute.make_rmem_tensor(cute.make_layout(WORDS), Int32)
                        p = src + ((done_r * UNROLL + u) * THREADS + tidx) * WORDS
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
                        p = dst + ((done_w * UNROLL + u) * THREADS + tidx) * WORDS
                        cute.autovec_copy(acc, cute.make_tensor(p.align(16), cute.make_layout(WORDS)))
                    done_w += 1
        x = acc[0] ^ acc[1] ^ acc[2] ^ acc[3]
        if x == SINK:
            sink = cute.make_tensor(dst + tidx * WORDS, cute.make_layout(1))
            sink[0] = x

    @cute.jit
    def launcher(src: cute.Pointer, dst: cute.Pointer, reads: Int32, writes: Int32, steps: Int32,
                 stream: cuda.CUstream):
        kernel(src, dst, reads, writes, steps).launch(
            grid=((steps + block_steps - 1) // block_steps, 1, 1), block=(THREADS, 1, 1), stream=stream)

    p = make_ptr(Int32, 4096, cute.AddressSpace.gmem, assumed_align=16)
    one = Int32(1)
    return cute.compile(launcher, p, p, one, one, one, cuda.CUstream(0))


def stream_shape(read_bytes: int, write_bytes: int) -> tuple[int, int, int]:
    """Steps that read, steps that write, and the stream's length in steps, for about 1 GiB
    moved in the ratio read_bytes : write_bytes, kept to the nearest step (1/32768)."""
    total = L2_BUFFER_SIZE // STEP_BYTES
    reads = round(total * read_bytes / (read_bytes + write_bytes))
    return reads, total - reads, max(reads, total - reads)


@lru_cache(maxsize=None)
def _stream_samples(reads: int, writes: int, steps: int, block_steps: int) -> tuple[float, ...]:
    """GB/s of the stream in each replay of its graph."""
    # a read-only stream still needs a dst for its sink, and a write-only one a src
    src = torch.empty(max(reads, 1) * STEP_BYTES // 4, dtype=torch.int32, device="cuda")
    dst = torch.empty(max(writes, 1) * STEP_BYTES // 4, dtype=torch.int32, device="cuda")
    compiled = compile_stream(block_steps)

    def launch(s, *, out):
        compiled(make_ptr(Int32, s.data_ptr(), cute.AddressSpace.gmem, assumed_align=16),
                 make_ptr(Int32, out.data_ptr(), cute.AddressSpace.gmem, assumed_align=16),
                 reads, writes, steps, cuda.CUstream(torch.cuda.current_stream().cuda_stream))
        return out

    return tuple((reads + writes) * STEP_BYTES / us / 1e3 for us in measure_times(launch, (src,), dst))


def _stream_gbps(reads: int, writes: int, steps: int, block_steps: int) -> float:
    """GB/s of the stream: the median of its replays, as a kernel is timed."""
    return median(_stream_samples(reads, writes, steps, block_steps))


def stream_bandwidth(read_bytes: int, write_bytes: int) -> float:
    """GB/s of the stream kernel in the ratio read_bytes : write_bytes, timed as a kernel is:
    the fastest over the block lengths in BLOCK_STEPS."""
    return max(_stream_gbps(*stream_shape(read_bytes, write_bytes), b) for b in BLOCK_STEPS)


def stream_replays(read_bytes: int, write_bytes: int) -> tuple[float, ...]:
    """GB/s in each replay of the block length that stream_bandwidth picks."""
    shape = stream_shape(read_bytes, write_bytes)
    return _stream_samples(*shape, max(BLOCK_STEPS, key=lambda b: _stream_gbps(*shape, b)))


def main():
    """The stream against torch's own kernels at the same ratios."""
    n = 2**27
    x, y = (torch.randn(n, dtype=torch.bfloat16, device="cuda") for _ in range(2))
    torch_ops = [("read only", lambda a, *, out: torch.sum(a, 0, out=out), (x,), torch.empty((), dtype=torch.bfloat16, device="cuda")),
                 ("1:1", lambda a, *, out: out.copy_(a), (x,), torch.empty_like(x)),
                 ("2:1", lambda a, b, *, out: torch.add(a, b, out=out), (x, y), torch.empty_like(x))]
    for name, fn, inputs, out in torch_ops:
        read, written = sum(t.nbytes for t in inputs), out.nbytes
        torch_gbps = (read + written) / measure(fn, inputs, out) / 1e3
        each = "  ".join(f"{b}: {_stream_gbps(*stream_shape(read, written), b):6.1f}" for b in BLOCK_STEPS)
        best = stream_bandwidth(read, written)
        print(f"{name:>9}: stream {best:6.1f} GB/s, torch {torch_gbps:6.1f} GB/s, stream/torch {best / torch_gbps:.3f}"
              f"  (GB/s by steps per block, {each})")


if __name__ == "__main__":
    main()
