"""Are the gaps between the stream reference and torch, and softmax forward's "of ref", above
run-to-run noise? For each ratio (read only, 1:1, 2:1) every round times torch's kernel at that
ratio and the stream at every block length, in alternating order; the round's reference is the
fastest block length, as in the harness. Softmax forward is timed the same way against the 1:1
stream at three row lengths. Reports, per line, the median of the per-round ratios (torch or
softmax GB/s over the round's reference), a bootstrap 95% interval of that median, and the min
and max; and the stream's median GB/s at each block length.
Run from the repo root: python experiments/ref_noise.py [rounds]."""

import random
import statistics
import sys

import torch

from sol_eval.cases import Case
from sol_eval.measure import measure
from sol_eval.ops import OPS
from sol_eval.stream import BLOCK_STEPS, _stream_samples, stream_shape

ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 12
BOOT = 2000
rng = random.Random(4)


def interval(xs):
    meds = sorted(statistics.median(rng.choices(xs, k=len(xs))) for _ in range(BOOT))
    return meds[int(0.025 * BOOT)], meds[int(0.975 * BOOT) - 1]


def stream_round(read, written):
    # timed again every round: _stream_samples keeps its first timing, so call the function it wraps
    return {b: statistics.median(_stream_samples.__wrapped__(*stream_shape(read, written), b)) for b in BLOCK_STEPS}


n = 2**27
x, y = (torch.randn(n, dtype=torch.bfloat16, device="cuda") for _ in range(2))
lines = [("torch sum, read only", lambda a, *, out: torch.sum(a, 0, out=out), (x,), torch.empty((), dtype=torch.bfloat16, device="cuda")),
         ("torch copy, 1:1", lambda a, *, out: out.copy_(a), (x,), torch.empty_like(x)),
         ("torch add, 2:1", lambda a, b, *, out: torch.add(a, b, out=out), (x, y), torch.empty_like(x))]
softmax = OPS["softmax_fwd"]
for cols in (4096, 32768, 131072):
    case = Case(n // cols, cols, torch.bfloat16)
    inputs = softmax.make_inputs(case, torch.Generator("cuda").manual_seed(case.seed))
    out = softmax.make_out(*inputs)
    lines.append((f"softmax_fwd {n // cols} x {cols}", softmax.build(*inputs), inputs, out))

print(f"{torch.cuda.get_device_name()}, {ROUNDS} rounds per line; ratio = GB/s over the round's stream reference")
print(f"{'line':>28} {'median':>7} {'95% interval':>16} {'min':>6} {'max':>6}   stream GB/s by steps per block (median)")
for name, fn, inputs, out in lines:
    read, written = sum(t.nbytes for t in inputs), out.nbytes
    ratios, per_block = [], {b: [] for b in BLOCK_STEPS}
    for r in range(ROUNDS):
        if r % 2 == 0:
            gbps = (read + written) / measure(fn, inputs, out) / 1e3
            s = stream_round(read, written)
        else:
            s = stream_round(read, written)
            gbps = (read + written) / measure(fn, inputs, out) / 1e3
        for b, v in s.items():
            per_block[b].append(v)
        ratios.append(gbps / max(s.values()))
    lo, hi = interval(ratios)
    blocks = "  ".join(f"{b}: {statistics.median(v):6.1f}" for b, v in per_block.items())
    print(f"{name:>28} {statistics.median(ratios):>7.4f} {f'{lo:.4f} to {hi:.4f}':>16} {min(ratios):>6.3f} {max(ratios):>6.3f}   {blocks}")
