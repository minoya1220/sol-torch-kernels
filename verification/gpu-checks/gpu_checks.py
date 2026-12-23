"""GPU checks for one branch of sol-torch-kernels: correctness against the harness's own
float64 references, and a small-case subset for compute-sanitizer.

    python gpu_checks.py correct OUTDIR     dev + held-out (seed 4) + tiny-shape cases, every op
    python gpu_checks.py select OUTDIR      pick a small-case subset per op
    python gpu_checks.py sanitize OUTDIR TAG [N]   run N cases per op of that subset
    python gpu_checks.py bias OUTDIR        mean signed error vs the float64 reference, per op

Uses only the harness's own make_inputs, check and OPS, so it works on every branch.
"""

import dataclasses
import json
import re
import os
import sys
import time
import traceback

import torch

from sol_eval.check import check
from sol_eval.ops import OPS
from sol_eval.run import make_inputs

if os.environ.get("ONLY_OPS"):  # a regex over op names, to split a long branch over jobs
    import re
    OPS = {k: v for k, v in OPS.items() if re.search(os.environ["ONLY_OPS"], k)}


def tiny_cases(op):
    """Shapes at the edge of what a kernel tiles: a single element, one row of 1-3, one long
    column. Only for ops whose cases have rows and cols."""
    try:
        base = op.dev_cases()[0]
    except Exception:
        return []
    names = {f.name for f in dataclasses.fields(base)}
    if not {"rows", "cols"} <= names:
        return []
    out = []
    for rows, cols in ((1, 1), (1, 2), (1, 3), (2, 1), (2049, 1), (1, 131073)):
        for dtype in (torch.bfloat16, torch.float32):
            kw = {"rows": rows, "cols": cols}
            if "dtype" in names:
                kw["dtype"] = dtype
            out.append(dataclasses.replace(base, **kw))
    return out


def numel(inputs):
    return sum(x.numel() for x in inputs if isinstance(x, torch.Tensor))


def run_case(op, case):
    """'pass', 'rejected' (the builder refused the case with an assert), or the failure."""
    inputs, options = make_inputs(op, case), op.options(case)
    n = numel(inputs)
    try:
        fn = op.build(*inputs, **options)
    except AssertionError as e:
        return "rejected", f"AssertionError: {e}", n
    try:
        failure = check(op, fn, inputs, options)
    except Exception as e:
        failure = f"{type(e).__name__}: {e}"
    torch.cuda.synchronize()
    return ("pass" if failure is None else "fail"), failure, n


def correct(outdir):
    os.makedirs(outdir, exist_ok=True)
    log = open(os.path.join(outdir, "correct.jsonl"), "w")
    selection = {}
    for name, op in OPS.items():
        t0 = time.time()
        sets = []
        for label, getter in (("dev", op.dev_cases), ("heldout", op.heldout_cases), ("tiny", lambda: tiny_cases(op))):
            try:
                sets.append((label, list(getter())))
            except Exception as e:
                log.write(json.dumps({"op": name, "set": label, "status": "error",
                                      "failure": f"cases: {type(e).__name__}: {e}"}) + "\n")
        sizes = []
        counts = {}
        for label, cases in sets:
            for i, case in enumerate(cases):
                try:
                    status, failure, n = run_case(op, case)
                except Exception as e:  # inputs could not be made, or the context died
                    status, failure, n = "error", f"{type(e).__name__}: {e}\n{traceback.format_exc()[-600:]}", -1
                counts[status] = counts.get(status, 0) + 1
                if status != "pass":
                    log.write(json.dumps({"op": name, "set": label, "i": i, "case": str(case),
                                          "status": status, "failure": failure}) + "\n")
                if status == "pass" and n > 0:
                    sizes.append((n, label, i))
                if status == "error" and "illegal" in (failure or "").lower():
                    log.write(json.dumps({"op": name, "status": "context-lost"}) + "\n")
                    log.flush()
                    sys.exit(3)
        sizes.sort()
        # smallest four, and two near the 30th percentile so several blocks and partial tiles run
        pick = sizes[:4] + sizes[len(sizes) * 3 // 10: len(sizes) * 3 // 10 + 2]
        selection[name] = [(label, i) for n, label, i in pick if n <= 2**21]
        json.dump(selection, open(os.path.join(outdir, "selection-from-correct.json"), "w"))
        log.write(json.dumps({"op": name, "summary": counts, "seconds": round(time.time() - t0, 1)}) + "\n")
        log.flush()
        print(name, counts, flush=True)


def all_cases(op):
    sets = {}
    for label, getter in (("dev", op.dev_cases), ("heldout", op.heldout_cases), ("tiny", lambda: tiny_cases(op))):
        try:
            sets[label] = list(getter())
        except Exception:
            sets[label] = []
    return sets


def select(outdir):
    """Pick, without running any kernel, each op's four smallest cases and two near the 30th
    percentile of input size, so several blocks and partial tiles run under the sanitizer."""
    os.makedirs(outdir, exist_ok=True)
    selection = {}
    for name, op in OPS.items():
        sizes = []
        for label, cases in all_cases(op).items():
            for i, case in enumerate(cases):
                try:
                    inputs = make_inputs(op, case)
                except Exception:
                    continue
                sizes.append((numel(inputs), label, i))
                del inputs
        sizes.sort()
        k = len(sizes) * 3 // 10
        selection[name] = [(label, i) for n, label, i in sizes[:4] + sizes[k:k + 2] if 0 < n <= 2**21]
        torch.cuda.empty_cache()
    json.dump(selection, open(os.path.join(outdir, "selection.json"), "w"))
    print(sum(len(v) for v in selection.values()), "cases over", len(selection), "ops", flush=True)


def sanitize(outdir, tag, per_op):
    selection = json.load(open(os.path.join(outdir, "selection.json")))
    log = open(os.path.join(outdir, f"sanitize-{tag}.jsonl"), "w")
    for name, picks in selection.items():
        op = OPS[name]
        sets = all_cases(op)
        for label, i in picks[:per_op]:
            case = sets[label][i]
            t0 = time.time()
            try:
                status, failure, n = run_case(op, case)
            except Exception as e:
                status, failure, n = "error", f"{type(e).__name__}: {e}", -1
            log.write(json.dumps({"op": name, "case": str(case), "status": status, "failure": failure,
                                  "seconds": round(time.time() - t0, 1)}) + "\n")
            log.flush()
        print(tag, name, flush=True)


def signed_error(x, ref, rule, sum_size=None):
    """As sol_eval.check.error, keeping the sign: (x - ref) in units of eps of x's dtype, scaled
    the way the op's rule scales it, over the elements where ref rounded to x's dtype is finite."""
    info = torch.finfo(x.dtype)
    finite = ref.to(x.dtype).isfinite()
    r = ref[finite]
    floor = info.tiny
    if rule == "max_scaled" and r.numel() > 0:
        floor = max(info.eps * r.abs().max().item(), info.tiny)
    scale = r.abs()
    if rule == "sum_scaled":
        scale = torch.maximum(scale, torch.finfo(torch.float32).eps / info.eps * sum_size[finite])
    scale = scale.clamp_min(floor)
    e = (x.double()[finite] - r) / (info.eps * scale)
    return e[e.isfinite()]


class Acc:
    def __init__(self):
        self.n, self.s, self.ss = 0, 0.0, 0.0

    def add(self, e):
        self.n += e.numel(); self.s += e.sum().item(); self.ss += (e * e).sum().item()

    def stats(self):
        if self.n == 0:
            return {"n": 0}
        m = self.s / self.n
        var = max(self.ss / self.n - m * m, 0.0)
        se = (var / self.n) ** 0.5
        return {"n": self.n, "mean": m, "rms": (self.ss / self.n) ** 0.5, "z": (m / se) if se > 0 else 0.0}


def bias(outdir, seeds=int(os.environ.get("BIAS_SEEDS", "3")), cap=2**24, per_op_s=float(os.environ.get("BIAS_OP_S", "30"))):
    """Each op's mean signed error against the float64 reference, and torch's on the same inputs,
    over its dev and held-out cases, each run with several extra seeds. A kernel whose errors all
    lean one way can pass the per-element bound and still drift in a long sum or a training run."""
    from sol_eval.check import references, as_tuple
    os.makedirs(outdir, exist_ok=True)
    log = open(os.path.join(outdir, "bias.jsonl"), "w")
    only = os.environ.get("BIAS_OPS")  # a regex: run the bias check on these ops alone
    for name, op in OPS.items():
        if only and not re.search(only, name):
            continue
        t0 = time.time()
        rules = op.rule if isinstance(op.rule, tuple) else (op.rule,)
        acc_k = [Acc() for _ in rules]; acc_t = [Acc() for _ in rules]
        ncase = 0
        for label, cases in all_cases(op).items():
            if label == "tiny":
                continue
            for case in cases:
                for k in range(seeds):
                    if time.time() - t0 > per_op_s:
                        break
                    c = dataclasses.replace(case, seed=1000 + 17 * k + case.seed) if k and hasattr(case, "seed") else case
                    try:
                        inputs, options = make_inputs(op, c), op.options(c)
                        if numel(inputs) > cap:
                            break
                        fn = op.build(*inputs, **options)
                        y = op.make_out(*inputs, **options)
                        fn(*inputs, out=y)
                        refs = references(op, inputs, options)
                    except Exception:
                        break
                    for j, (yy, t, ref, rule, ssz) in enumerate(zip(as_tuple(y), *refs[:2], rules, refs[2])):
                        if yy is None or t is None or ref is None or not yy.is_floating_point():
                            continue
                        acc_k[j].add(signed_error(yy, ref, rule, ssz))
                        acc_t[j].add(signed_error(t, ref, rule, ssz))
                    ncase += 1
                    del inputs
                torch.cuda.empty_cache()
        rec = {"op": name, "runs": ncase, "seconds": round(time.time() - t0, 1),
               "kernel": [a.stats() for a in acc_k], "torch": [a.stats() for a in acc_t]}
        log.write(json.dumps(rec) + "\n"); log.flush()
        print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    mode, outdir = sys.argv[1], sys.argv[2]
    if mode == "correct":
        correct(outdir)
    elif mode == "select":
        select(outdir)
    elif mode == "bias":
        bias(outdir)
    else:
        sanitize(outdir, sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 6)
