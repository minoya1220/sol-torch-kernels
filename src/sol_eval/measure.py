"""CUDA-graph timing, ported from benchmark() in minoya1220/kernels utils/measure.py.
The harness always calls fn(*inputs, out=out), so the general argument handling is gone."""

from statistics import median

import torch

L2_BUFFER_SIZE = 2**30  # 1 GiB is larger than L2 on any current GPU


def copy_view(t):
    """A copy of t's whole allocation, viewed the same way, so that the copy keeps t's
    offset, strides and so its alignment. clone() would make it contiguous."""
    storage = t.untyped_storage().clone()
    return torch.empty(0, dtype=t.dtype, device=t.device).set_(storage, t.storage_offset(), t.shape, t.stride())


def make_copies(inputs, out, iters):
    """Copies of the call's tensors, enough that one replay of `iters` calls touches at least
    1 GiB, so that no call finds its data in L2. out is one tensor or a tuple of them."""
    outs = out if isinstance(out, tuple) else (out,)
    size = sum(t.untyped_storage().nbytes() for t in inputs) + sum(y.nbytes for y in outs)
    n = min(iters, -(-L2_BUFFER_SIZE // size))

    def clone_out():
        return tuple(y.clone() for y in outs) if isinstance(out, tuple) else out.clone()

    return [(tuple(copy_view(t) for t in inputs), clone_out()) for _ in range(n)]


ITERS = 100  # calls per graph replay


def capture(fn, inputs, out, *, warmup=20):
    """Warm fn up, then capture ITERS calls of it in one CUDA graph, cycling through copies of
    the call's tensors. Returns the graph and the copies it reads and writes."""
    copies = make_copies(inputs, out, ITERS)

    # launching on a side stream is only needed if fn caches the stream it was first called on
    s = torch.cuda.Stream()
    s.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(s):
        for i in range(warmup):
            x, y = copies[i % len(copies)]
            fn(*x, out=y)
    torch.cuda.current_stream().wait_stream(s)
    torch.cuda.synchronize()

    g = torch.cuda.CUDAGraph()
    with torch.cuda.graph(g):
        for i in range(ITERS):
            x, y = copies[i % len(copies)]
            fn(*x, out=y)
    g.replay()
    torch.cuda.synchronize()
    return g, copies


def time_graph(g, *, repeats=5) -> float:
    """Median time of one call in the graph, in microseconds."""
    start = torch.cuda.Event(enable_timing=True)
    end = torch.cuda.Event(enable_timing=True)
    times = []
    for _ in range(repeats):
        start.record()
        g.replay()
        end.record()
        torch.cuda.synchronize()
        times.append(start.elapsed_time(end) * 1000 / ITERS)
    return median(times)


def measure(fn, inputs, out) -> float:
    """Median time of one call of fn(*inputs, out=out), in microseconds."""
    g, _ = capture(fn, inputs, out)
    return time_graph(g)


def peak_bandwidth() -> float:
    """GB/s of torch's copy_ between two 1 GiB buffers, timed the same way as a kernel."""
    src = torch.empty(2**30, dtype=torch.uint8, device="cuda")
    us = measure(lambda x, *, out: out.copy_(x), (src,), torch.empty_like(src))
    return 2 * src.nbytes / us / 1e3
