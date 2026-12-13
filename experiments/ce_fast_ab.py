"""Is fast exp worth it? Times cross-entropy forward's window variant against window fast
(ex2.approx and a max without NaN checks), paired: each round times both on the same inputs,
in alternating order, and keeps the ratio window/fast. Reports, per shape, the median of the
per-round ratios, a bootstrap 95% interval of that median, and the min and max. Above 1 means
fast is faster. Both variants use the no-smoothing state where smoothing is 0.
Run from the repo root: python experiments/ce_fast_ab.py [rounds]."""

import random
import statistics
import sys

import torch

import sol_kernels.fused_ops as fo
import sol_kernels.reduction as red
from sol_eval.fused import CE_FWD, ce_case
from sol_eval.measure import measure

ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 40
BOOT = 2000


def build(op, inputs, options, fast):
    red.UNROLL, red.MIN_BLOCKS, red.LEAN, red.WINDOW = 1, 0, True, True
    fo.NO_SMOOTHING_OP, fo.FAST = True, fast
    fn = op.build(*inputs, **options)
    out = op.make_out(*inputs, **options)
    fn(*inputs, out=out)
    return fn, out


def median_interval(xs, rng):
    meds = sorted(statistics.median(rng.choices(xs, k=len(xs))) for _ in range(BOOT))
    return meds[int(0.025 * BOOT)], meds[int(0.975 * BOOT) - 1]


op = CE_FWD
rng = random.Random(4)
cases = [ce_case(2**27 // 32000, 32000, torch.bfloat16), ce_case(2**27 // 128256, 128256, torch.bfloat16),
         ce_case(2**27 // 128256, 128256, torch.bfloat16, label_smoothing=0.1)]
print(f"{torch.cuda.get_device_name()}, {ROUNDS} rounds per shape, ratio = window us / fast us")
print(f"{'shape':>32} {'window us':>10} {'fast us':>9} {'median ratio':>13} {'95% interval':>16} {'min':>6} {'max':>6}")
for case in cases:
    gen = torch.Generator("cuda").manual_seed(case.seed)
    inputs = op.make_inputs(case, gen)
    options = op.options(case)
    window, fast = build(op, inputs, options, False), build(op, inputs, options, True)
    ratios, tw, tf = [], [], []
    for r in range(ROUNDS):
        pair = [("w", window), ("f", fast)] if r % 2 == 0 else [("f", fast), ("w", window)]
        t = {name: measure(fn, inputs, out) for name, (fn, out) in pair}
        tw.append(t["w"]), tf.append(t["f"]), ratios.append(t["w"] / t["f"])
    lo, hi = median_interval(ratios, rng)
    shape = f"{case.shape[0]} x {case.shape[1]}, smoothing {dict(case.options)['label_smoothing']}"
    print(f"{shape:>32} {statistics.median(tw):>10.1f} {statistics.median(tf):>9.1f} {statistics.median(ratios):>13.4f} "
          f"{f'{lo:.4f} to {hi:.4f}':>16} {min(ratios):>6.3f} {max(ratios):>6.3f}")
