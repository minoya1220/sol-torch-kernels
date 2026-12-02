"""CUDA-graph timing, ported from benchmark() in minoya1220/kernels utils/measure.py.
The harness always calls fn(*inputs, out=out), so the general argument handling is gone."""

import threading
from contextlib import contextmanager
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
    1 GiB, so that no call finds its data in L2."""
    outs = out if isinstance(out, tuple) else (out,)  # an op may have several outputs
    size = sum(t.untyped_storage().nbytes() for t in inputs) + sum(t.nbytes for t in outs)
    n = min(iters, -(-L2_BUFFER_SIZE // max(size, 1)))
    clone = (lambda: tuple(t.clone() for t in out)) if isinstance(out, tuple) else out.clone
    return [(tuple(copy_view(t) for t in inputs), clone()) for _ in range(n)]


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


@contextmanager
def sampled_sm_clock(period: float = 0.01):
    """Reads the SM clock (MHz) from NVML every `period` seconds on a side thread while the
    block runs. Yields the list of samples, which is complete once the block ends."""
    samples, stop = [], threading.Event()
    device = torch.cuda.current_device()

    def sample():
        while not stop.is_set():
            samples.append(torch.cuda.clock_rate(device))
            stop.wait(period)

    thread = threading.Thread(target=sample)
    thread.start()
    try:
        yield samples
    finally:
        stop.set()
        thread.join()


def measure_eager(fn, inputs, out, *, warmup=20, repeats=5) -> float:
    """Median time of one call of fn(*inputs, out=out), in microseconds, from ITERS calls launched
    one after another without a graph, cycling through the same copies as capture. Only for a
    torch call that a graph cannot hold because it waits on the device, as masked_select does
    to size its output; the time then includes that wait, which is part of torch's call."""
    copies = make_copies(inputs, out, ITERS)
    for i in range(warmup):
        x, y = copies[i % len(copies)]
        fn(*x, out=y)
    torch.cuda.synchronize()
    start = torch.cuda.Event(enable_timing=True)
    end = torch.cuda.Event(enable_timing=True)
    times = []
    for _ in range(repeats):
        start.record()
        for i in range(ITERS):
            x, y = copies[i % len(copies)]
            fn(*x, out=y)
        end.record()
        torch.cuda.synchronize()
        times.append(start.elapsed_time(end) * 1000 / ITERS)
    return median(times)
