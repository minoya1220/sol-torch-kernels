"""CUDA-graph timing, ported from benchmark() in minoya1220/kernels utils/measure.py.
The harness always calls fn(*inputs, out=out), so the general argument handling is gone."""

import threading
from contextlib import contextmanager
from math import exp, log, sqrt
from statistics import mean, median, variance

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
    return median(graph_times(g, repeats=repeats))


def graph_times(g, *, repeats=5) -> list[float]:
    """Time of one call in each of `repeats` replays of the graph, in microseconds."""
    start = torch.cuda.Event(enable_timing=True)
    end = torch.cuda.Event(enable_timing=True)
    times = []
    for _ in range(repeats):
        start.record()
        g.replay()
        end.record()
        torch.cuda.synchronize()
        times.append(start.elapsed_time(end) * 1000 / ITERS)
    return times


def measure(fn, inputs, out) -> float:
    """Median time of one call of fn(*inputs, out=out), in microseconds."""
    return median(measure_times(fn, inputs, out))


def measure_times(fn, inputs, out) -> list[float]:
    """Time of one call of fn(*inputs, out=out) in each replay of its graph, in microseconds."""
    g, _ = capture(fn, inputs, out)
    return graph_times(g)


# two-sided 95% quantiles of Student's t, by degrees of freedom
T95 = {1: 12.706, 2: 4.303, 3: 3.182, 4: 2.776, 5: 2.571, 6: 2.447, 7: 2.365, 8: 2.306, 9: 2.262, 10: 2.228,
       12: 2.179, 14: 2.145, 16: 2.120, 18: 2.101, 20: 2.086, 30: 2.042}


def ratio_interval(values: list[float], reference_values: list[float]) -> tuple[float, float]:
    """A 95% interval for value / reference, from repeated measurements of each (GB/s of each
    graph replay): the standard error of the difference of the mean logs, with Student's t at
    the pooled degrees of freedom. It covers the jitter between replays in this run only, not a
    change of machine or of clock between runs, which has been larger."""
    a, b = [log(v) for v in values], [log(v) for v in reference_values]
    se = sqrt(variance(a) / len(a) + variance(b) / len(b))
    t = T95[max(k for k in T95 if k <= len(a) + len(b) - 2)]
    centre = mean(a) - mean(b)
    return exp(centre - t * se), exp(centre + t * se)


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
