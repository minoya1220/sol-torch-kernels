"""Are 32-byte (256-bit) global loads and stores faster than 16-byte ones on this card? On
sm_120, ld.global.v8.b32 compiles to one LDG.E.ENL2.256 (and the store to one STG.E.ENL2.256),
and the builders emit it when VECTOR_BYTES is 32. Paired test: each round times the 16-byte
and the 32-byte variant of the same kernel on the same inputs, in alternating order, and keeps
the ratio t16 / t32 (above 1: 32 bytes is faster). Reports per kernel the median ratio, a
bootstrap 95% interval of it, both medians in GB/s and the SM clock range.
Kernels: the stream reference at read-only, 1:1 and 2:1 (each the best of its block lengths,
as the harness takes it), and the builders' add, neg and sum in bf16 and float32 on 2**27
elements. Each builder variant first passes the harness check on a small case.
With "stream" after the rounds, only the 1:1 and 2:1 streams, three
variants against the 16-byte stream as the harness runs it: 32 bytes as the compiler unrolls it (at 4 steps per block it unrolls the
32-byte loop over steps 4 times and the 16-byte one not at all), 32 bytes with that loop not
unrolled, and 16 bytes with it unrolled twice. Each variant's block length is picked once, the
fastest of BLOCK_STEPS, and then timed in pairs: one timing of the stream moves about 600 GiB
(capture, warm-up and 5 replays of 100 calls), so taking the best of four block lengths in every
round ran past 30 minutes. At 10 rounds that is about 150 timings, about 5 minutes on a 5060 Ti.
Run from the repo root: python experiments/wide_loads.py [rounds] [stream], e.g. 10 stream"""

import random
import statistics
import sys
import threading
import time
from functools import partial

import torch

import sol_eval.stream as st
import sol_kernels.elementwise as ew
import sol_kernels.reduction as red
from sol_eval.cases import Case, ReductionCase
from sol_eval.check import check
from sol_eval.measure import measure
from sol_eval.ops import OPS

print = partial(print, flush=True)  # progress shows in a piped log as it happens

ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 20
BOOT = 2000

try:
    import pynvml
    pynvml.nvmlInit()
    HANDLE = pynvml.nvmlDeviceGetHandleByIndex(torch.cuda.current_device())
except Exception as e:
    print(f"NVML unavailable ({e}); clocks not sampled")
    HANDLE = None


def with_clock(timer):
    """timer() -> us, with the mean SM clock (MHz) sampled while it ran."""
    if HANDLE is None:
        return timer(), float("nan")
    sm, stop = [], threading.Event()

    def sample():
        while not stop.is_set():
            sm.append(pynvml.nvmlDeviceGetClockInfo(HANDLE, pynvml.NVML_CLOCK_SM))
            stop.wait(0.01)

    thread = threading.Thread(target=sample)
    thread.start()
    try:
        us = timer()
    finally:
        stop.set()
        thread.join()
    return us, statistics.mean(sm) if sm else float("nan")


def median_interval(xs, rng):
    meds = sorted(statistics.median(rng.choices(xs, k=len(xs))) for _ in range(BOOT))
    return meds[int(0.025 * BOOT)], meds[int(0.975 * BOOT) - 1]


def set_width(nbytes):
    ew.VECTOR_BYTES = red.VECTOR_BYTES = nbytes


def stream_timer(read, write, words, outer_unroll=-1, block_steps=None):
    """us of the stream at this ratio and width: at block_steps steps per block, or the best of
    BLOCK_STEPS on every call, as the harness takes it."""
    shape = st.stream_shape(read, write)
    moved = (shape[0] + shape[1]) * st.STEP_BYTES
    lengths = st.BLOCK_STEPS if block_steps is None else (block_steps,)
    def timer():
        return moved / max(st._stream_gbps.__wrapped__(*shape, b, words, outer_unroll) for b in lengths) / 1e3
    return timer, moved


def best_block(read, write, words, outer_unroll):
    """The fastest block length for this stream, one timing each."""
    shape = st.stream_shape(read, write)
    gbps = {b: st._stream_gbps.__wrapped__(*shape, b, words, outer_unroll) for b in st.BLOCK_STEPS}
    best = max(gbps, key=gbps.get)
    print(f"  {read}:{write} {4 * words} B, unroll {outer_unroll}: " + ", ".join(f"{b} steps {g:.1f}" for b, g in gbps.items())
          + f" GB/s; using {best}")
    return best


def op_timer(name, case, small):
    """Per width, a timer of the builder's kernel for op `name` on case, after the harness
    check on small at that width."""
    op = OPS[name]
    gen = torch.Generator("cuda").manual_seed(case.seed)
    inputs, options = op.make_inputs(case, gen), op.options(case)
    small_inputs = op.make_inputs(small, torch.Generator("cuda").manual_seed(small.seed))
    timers = {}
    for width in (16, 32):
        set_width(width)
        failure = check(op, op.build(*small_inputs, **op.options(small)), small_inputs, op.options(small))
        print(f"{name} {case.dtype} at {width} bytes: harness check {failure or 'pass'}")
        fn, out = op.build(*inputs, **options), op.make_out(*inputs, **options)
        timers[width] = (lambda fn=fn, out=out: measure(fn, inputs, out))
    set_width(16)
    return timers, op.nbytes(*inputs, **options)


rng = random.Random(4)
STREAM_ONLY = len(sys.argv) > 2 and sys.argv[2] == "stream"


def report(label, timers, nbytes, base=16, other=32):
    ratios, ta, tb, clocks = [], [], [], []
    for i in range(ROUNDS):
        order = (base, other) if i % 2 == 0 else (other, base)
        t = {w: with_clock(timers[w]) for w in order}
        ta.append(t[base][0]), tb.append(t[other][0]), ratios.append(t[base][0] / t[other][0])
        clocks += [t[base][1], t[other][1]]
    lo, hi = median_interval(ratios, rng)
    print(f"{label:>26} {nbytes / statistics.median(ta) / 1e3:>8.1f} {nbytes / statistics.median(tb) / 1e3:>8.1f} "
          f"{statistics.median(ratios):>13.4f} {f'{lo:.4f} to {hi:.4f}':>18} {min(ratios):>6.3f} {max(ratios):>6.3f} "
          f"{f'{min(clocks):.0f}-{max(clocks):.0f}':>12}")


if STREAM_ONLY:
    t0 = time.time()
    print(f"{torch.cuda.get_device_name()}, {ROUNDS} rounds, ratio = 16-byte us / variant us")
    variants = {"32 B, compiler's unroll": (8, -1), "32 B, steps not unrolled": (8, 1), "16 B, steps unrolled 2x": (4, 2)}
    rows = []
    for label, (r, w) in {"1:1": (1, 1), "2:1": (2, 1)}.items():
        print(f"{label}: picking block lengths ({time.time() - t0:.0f} s)")
        base, moved = stream_timer(r, w, 4, -1, best_block(r, w, 4, -1))
        for name, (words, unroll) in variants.items():
            variant, _ = stream_timer(r, w, words, unroll, best_block(r, w, words, unroll))
            rows.append((f"{label} {name}", {16: base, 32: variant}, moved))
    print(f"\n{'stream, variant':>26} {'GB/s 16':>8} {'GB/s var':>8} {'median ratio':>13} {'95% interval':>18} {'min':>6} {'max':>6} {'SM MHz':>12}")
    for label, timers, moved in rows:
        report(label, timers, moved)
    print(f"done in {time.time() - t0:.0f} s")
    sys.exit(0)

print(f"{torch.cuda.get_device_name()}, {ROUNDS} rounds, ratio = 16-byte us / 32-byte us")
kernels = {}
for label, (r, w) in {"stream read-only": (1, 0), "stream 1:1": (1, 1), "stream 2:1": (2, 1)}.items():
    (t16, moved), (t32, _) = stream_timer(r, w, 4), stream_timer(r, w, 8)
    kernels[label] = ({16: t16, 32: t32}, moved)
n = 2**27
for dtype in (torch.bfloat16, torch.float32):
    tag = "bf16" if dtype is torch.bfloat16 else "f32"
    rows = n // 4096 if dtype is torch.bfloat16 else n // 8192
    kernels[f"add {tag}"] = op_timer("add", Case(rows, n // rows, dtype), Case(63, 1021, dtype))
    kernels[f"neg {tag}"] = op_timer("neg", Case(rows, n // rows, dtype), Case(63, 1021, dtype))
    kernels[f"sum {tag} rows"] = op_timer("sum", ReductionCase((rows, n // rows), -1, dtype), ReductionCase((63, 1021), -1, dtype))

print(f"\n{'kernel':>18} {'GB/s 16':>8} {'GB/s 32':>8} {'median ratio':>13} {'95% interval':>18} {'min':>6} {'max':>6} {'SM MHz':>12}")
for label, (timers, nbytes) in kernels.items():
    ratios, t16s, t32s, clocks = [], [], [], []
    for i in range(ROUNDS):
        order = (16, 32) if i % 2 == 0 else (32, 16)
        t = {w: with_clock(timers[w]) for w in order}
        t16s.append(t[16][0]), t32s.append(t[32][0]), ratios.append(t[16][0] / t[32][0])
        clocks += [t[16][1], t[32][1]]
    lo, hi = median_interval(ratios, rng)
    print(f"{label:>18} {nbytes / statistics.median(t16s) / 1e3:>8.1f} {nbytes / statistics.median(t32s) / 1e3:>8.1f} "
          f"{statistics.median(ratios):>13.4f} {f'{lo:.4f} to {hi:.4f}':>18} {min(ratios):>6.3f} {max(ratios):>6.3f} "
          f"{f'{min(clocks):.0f}-{max(clocks):.0f}':>12}")
