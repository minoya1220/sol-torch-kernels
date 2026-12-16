"""Fast exp in the window updates: accurate against the bound or not? With no argument, runs
itself once with the accurate exp and once with SOL_EXP_FAST=1 (exp as ex2.approx.ftz, the
window's max without NaN checks), each in its own process since the switch is read at import.
Each child runs every dev case and every held-out case (seed 4, as run.py --heldout) of
cross_entropy_fwd, logsumexp and softmax_fwd through the harness check, and records per output
the worst error as a fraction of the harness bound: error / (K x max(torch's error, 1)), the
quantity the check passes when it is at most 1. Prints, per op, case set, dtype and output, the
worst fraction for each variant, the fast/accurate ratio and the pass counts, then applies the
rule: keep fast exp if its worst stays at or under 0.5 and at most 2x the accurate worst.
Run from the repo root: python -u experiments/fast_exp_check.py"""

import json
import os
import subprocess
import sys
import time
from collections import defaultdict
from functools import partial

print = partial(print, flush=True)
OP_NAMES = ("cross_entropy_fwd", "logsumexp", "softmax_fwd")


def child():
    import torch

    from sol_eval.check import K, as_tuple, compare_all, error, references
    from sol_eval.run import OPS, make_inputs

    for name in OP_NAMES:
        op = OPS[name]
        for heldout in (False, True):
            cases = op.heldout_cases() if heldout else op.dev_cases()
            t0 = time.time()
            for case in cases:
                inputs, options = make_inputs(op, case), op.options(case)
                try:
                    fn = op.build(*inputs, **options)
                    y = op.make_out(*inputs, **options)
                    fn(*inputs, out=y)
                    refs = references(op, inputs, options)
                    failure = compare_all(op, y, refs)
                    ys = as_tuple(y)
                    rules = op.rule if isinstance(op.rule, tuple) else (op.rule,) * len(ys)
                    worst = []
                    for yi, t, ref, rule, size in zip(ys, *refs[:2], rules, refs[2]):
                        if rule == "exact":
                            worst.append(None)
                            continue
                        e_y, e_t = error(yi, ref, rule, size), error(t, ref, rule, size)
                        bound = K[rule] * e_t.nan_to_num(nan=1.0, posinf=1.0).clamp_min(1.0)
                        worst.append((e_y / bound).nan_to_num(float("inf")).max().item() if e_y.numel() else 0.0)
                except Exception as e:  # a crash fails the case
                    failure, worst = f"{type(e).__name__}: {e}", []
                dtype = str(getattr(case, "dtype", "?")).replace("torch.", "")
                print("RESULT " + json.dumps({"op": name, "set": "heldout" if heldout else "dev", "dtype": dtype,
                                              "case": str(case), "passed": failure is None, "failure": failure,
                                              "worst": worst}))
                del inputs
                torch.cuda.empty_cache()
            print(f"  {name} {'heldout' if heldout else 'dev'}: {len(cases)} cases in {time.time() - t0:.0f} s")


def parent():
    import torch
    print(f"{torch.cuda.get_device_name()}, held-out seed {os.environ.get('SOL_HELDOUT_SEED', '4')}")
    results = {}
    for variant in ("accurate", "fast"):
        env = dict(os.environ, SOL_EXP_FAST="1" if variant == "fast" else "0")
        print(f"{variant}: running")
        t0 = time.time()
        proc = subprocess.Popen([sys.executable, "-u", __file__, "child"], env=env, stdout=subprocess.PIPE, text=True)
        rows = []
        for line in proc.stdout:
            if line.startswith("RESULT "):
                rows.append(json.loads(line[7:]))
            else:
                print(line, end="")
        if proc.wait() != 0:
            print(f"{variant}: child exited with {proc.returncode}")
        results[variant] = rows
        print(f"{variant}: {len(rows)} cases in {time.time() - t0:.0f} s")

    def summarize(rows):
        worst, passed, total, fails = defaultdict(float), defaultdict(int), defaultdict(int), []
        for r in rows:
            key = (r["op"], r["set"], r["dtype"])
            total[key] += 1
            passed[key] += r["passed"]
            if not r["passed"]:
                fails.append(r)
            for i, w in enumerate(r["worst"]):
                if w is not None:
                    worst[key + (i,)] = max(worst[key + (i,)], w)
        return worst, passed, total, fails

    acc, fast = summarize(results["accurate"]), summarize(results["fast"])
    print(f"\n{'op':>18} {'set':>8} {'dtype':>9} {'out':>3} {'accurate':>9} {'fast':>9} {'fast/acc':>9}")
    for key in sorted(set(acc[0]) | set(fast[0])):
        a, f = acc[0].get(key, float("nan")), fast[0].get(key, float("nan"))
        print(f"{key[0]:>18} {key[1]:>8} {key[2]:>9} {key[3]:>3} {a:>9.4f} {f:>9.4f} {f / a if a else float('inf'):>9.2f}")
    print(f"\n{'op':>18} {'set':>8} {'dtype':>9} {'accurate pass':>14} {'fast pass':>10}")
    for key in sorted(set(acc[2]) | set(fast[2])):
        print(f"{key[0]:>18} {key[1]:>8} {key[2]:>9} {f'{acc[1][key]}/{acc[2][key]}':>14} {f'{fast[1][key]}/{fast[2][key]}':>10}")
    for variant, (_, _, _, fails) in (("accurate", acc), ("fast", fast)):
        for r in fails:
            print(f"FAIL {variant} {r['op']} {r['set']} {r['case']}: {r['failure']}")

    print("\nrule: keep fast exp if its worst <= 0.5 of the bound and <= 2x the accurate worst, per op")
    for name in OP_NAMES:
        keys = [k for k in set(acc[0]) | set(fast[0]) if k[0] == name]
        wa = max((acc[0].get(k, 0.0) for k in keys), default=float("nan"))
        wf = max((fast[0].get(k, 0.0) for k in keys), default=float("nan"))
        allpass = not any(r["op"] == name for r in fast[3])
        keep = allpass and wf <= 0.5 and wf <= 2 * wa
        print(f"{name:>18}: accurate worst {wa:.4f}, fast worst {wf:.4f}, fast all pass {allpass}: "
              f"{'keep' if keep else 'drop'}")


if __name__ == "__main__":
    child() if sys.argv[1:] == ["child"] else parent()
