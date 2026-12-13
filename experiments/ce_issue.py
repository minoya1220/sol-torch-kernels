"""Cutting per-element instructions in cross-entropy forward. Times PR 20's CE forward as built
today against variants, torch.compile and torch, interleaved, at 4194 x 32000 bf16, and checks
each variant against the float64 reference with the harness's own rule, printing the worst
error against the bound. The third case has label smoothing 0.1, which keeps the row's sum:
there lean and window use the five-part state, and the no-smoothing switch has no effect.

Variants (module switches on this scratch branch; registers from ptxas, sm_120a):
- builder: as today. 117 regs.
- min3: a register cap for 3 blocks per SM. 80 regs, 56 B spilled.
- lean: the target (stride 0 along the row) loaded once, the inside-the-row test once per
  window, and no label-smoothing sum when smoothing is 0. Same order and math as the builder.
- window: lean, plus each window folded at once: the window's max, one rescale, then one exp
  per element (libdevice expf). 48 regs.
- window fast: window, with exp as one multiply and ex2.approx.ftz, and a max without NaN
  checks (a NaN still reaches the sum). 45 regs.
Run from the repo root: python experiments/ce_issue.py."""

import statistics

import torch

import sol_kernels.fused_ops as fo
import sol_kernels.reduction as red
from sol_eval.check import K, compare_all, error
from sol_eval.fused import CE_FWD, ce_case
from sol_eval.measure import measure

VARIANTS = {  # MIN_BLOCKS, LEAN, NO_SMOOTHING_OP, WINDOW, FAST
    "builder": (0, False, False, False, False),
    "min3": (3, False, False, False, False),
    "lean": (0, True, True, False, False),
    "window": (0, True, True, True, False),
    "window fast": (0, True, True, True, True),
}
ROUNDS = 5


def worst_against_bound(op, out, references):
    """Per output under an error rule: the largest error in ulp, and the largest error over
    its bound (the harness passes an output when this is at most 1)."""
    parts = []
    for i, (y, t, ref, rule, size) in enumerate(zip(out, *references[:2], op.rule, references[2])):
        if rule == "exact":
            continue
        e_y, e_t = error(y, ref, rule, size), error(t, ref, rule, size)
        bound = K[rule] * e_t.nan_to_num(nan=1.0, posinf=1.0).clamp_min(1.0)
        parts.append(f"out{i} worst {e_y.max().item():.3g} ulp, worst/bound {(e_y / bound).max().item():.3g}")
    return "; ".join(parts)


def set_switches(minb, lean, ns, window, fast):
    red.UNROLL, red.MIN_BLOCKS, red.LEAN, red.WINDOW = 1, minb, lean, window
    fo.NO_SMOOTHING_OP, fo.FAST = ns, fast


op = CE_FWD
cases = [ce_case(2**27 // v, v, torch.bfloat16) for v in (32000, 128256)]
cases.append(ce_case(2**27 // 128256, 128256, torch.bfloat16, label_smoothing=0.1))  # the smoothing path
for case in cases:
    gen = torch.Generator("cuda").manual_seed(case.seed)
    inputs = op.make_inputs(case, gen)
    options = op.options(case)
    print(f"\n{torch.cuda.get_device_name()}, case {case}")

    torch_out = op.make_out(*inputs, **options)
    op.torch_fn(*inputs, out=torch_out, **options)
    references = (torch_out, op.ref64(*inputs, **options), op.sum_size(*inputs, **options))

    fns = {}
    for name, sw in VARIANTS.items():
        set_switches(*sw)
        fn = op.build(*inputs, **options)
        out = op.make_out(*inputs, **options)
        fn(*inputs, out=out)
        fns[name] = (fn, out)
    set_switches(0, False, False, False, False)

    base = fns["builder"][1]
    for name, (_, out) in fns.items():
        same = all(torch.equal(a, b) for a, b in zip(out, base))
        failure = compare_all(op, out, references)
        print(f"{name:>12}: equal to the builder: {same}; harness check: {failure or 'pass'}; "
              f"loss {out[0].item():.6f}, max |lse - builder| {(out[1] - base[1]).abs().max().item():.3g}")
        print(f"{'':>12}  {worst_against_bound(op, out, references)}")

    compiled = torch.compile(lambda *xs: op.torch_call(*xs, **options), dynamic=False, fullgraph=True)
    compiled(*inputs)
    times = {name: [] for name in [*VARIANTS, "torch.compile"]}
    for _ in range(ROUNDS):
        for name, (fn, out) in fns.items():
            times[name].append(measure(fn, inputs, out))
        times["torch.compile"].append(measure(lambda *xs, out: compiled(*xs), inputs, torch_out))
    nbytes = op.nbytes(*inputs, **options)
    ref = statistics.median(times["torch.compile"])
    print(f"{'kernel':>14} {'median us':>10} {'min':>8} {'max':>8} {'GB/s':>7} {'compile/this':>13}")
    for name, ts in times.items():
        m = statistics.median(ts)
        print(f"{name:>14} {m:>10.1f} {min(ts):>8.1f} {max(ts):>8.1f} {nbytes / m / 1e3:>7.0f} {ref / m:>13.3f}")
