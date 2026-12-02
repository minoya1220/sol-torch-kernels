"""Check and time one op, or every op, on this machine's GPU.

    python -m sol_eval.run softmax_fwd [--heldout] [--json report.json]
    python -m sol_eval.run --all [--heldout] [--json report.json]

--heldout runs the held-out cases instead of the dev cases; it needs SOL_HELDOUT_SEED.
Exits with status 1 if any case fails.
"""

import argparse
import importlib.metadata
import json
import sys
import time
from dataclasses import replace
from pathlib import Path

import torch

from sol_eval.check import check, check_graph
from sol_eval.cards import this_card
from sol_eval.measure import capture, measure, time_graph
from sol_eval.ops import OPS
from sol_eval.stream import stream_bandwidth


def make_inputs(op, case):
    return op.make_inputs(case, torch.Generator("cuda").manual_seed(case.seed))


def run_correctness(op, build, cases) -> list[dict]:
    results = []
    for case in cases:
        inputs, options = make_inputs(op, case), op.options(case)
        try:
            failure = check(op, build(*inputs, **options), inputs, options)
        except Exception as e:  # a crash fails the case
            failure = f"{type(e).__name__}: {e}"
        results.append({"case": str(case), "passed": failure is None, "failure": failure})
    return results


def run_performance(op, build, case, card, ceiling) -> dict:
    """Time one case. SoL is against the card's published limit: a memory-bound op's bandwidth
    over its DRAM bandwidth, and a compute-bound op's TFLOP/s over the dense rate of the
    instruction it uses, left out where the card has none. `ceiling` gives the measured GB/s
    of a stream with a memory-bound op's bytes read and written."""
    inputs, options = make_inputs(op, case), op.options(case)
    fn = build(*inputs, **options)
    failure = check(op, fn, inputs, options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    g, copies = capture(fn, inputs, op.make_out(*inputs, **options))
    us = time_graph(g)
    failure = check_graph(op, g, copies, make_inputs(op, replace(case, seed=case.seed + 1)), options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    # torch is timed in its usual call, which allocates its own output: relu(x, out=) launches
    # relu and then a copy into out. The outputs given to measure only size the L2 rotation.
    torch_us = measure(lambda *xs, out: op.torch_call(*xs, **options), inputs, op.make_out(*inputs, **options))
    result = {"case": str(case), "passed": True, "failure": None, "us": us, "torch_us": torch_us,
              "speedup": torch_us / us}
    if op.flops:
        result["tflops"] = op.flops(*inputs, **options) / us / 1e6
        if op.instruction(*inputs) in card.tflops:
            result["sol"] = result["tflops"] / card.tflops[op.instruction(*inputs)]
    else:
        nbytes = op.nbytes(*inputs, **options)
        out = op.make_out(*inputs, **options)
        written = sum(t.nbytes for t in (out if isinstance(out, tuple) else (out,)))
        gbps, ceiling_gbps = nbytes / us / 1e3, ceiling(nbytes - written, written)
        result |= {"gbps": gbps, "sol": gbps / card.dram_gbps, "ceiling_gbps": ceiling_gbps,
                   "of_ceiling": gbps / ceiling_gbps}
    if op.torch_backend:
        result["torch_backend"] = op.torch_backend(*inputs, **options)
    return result


def correctness_cases(op, heldout):
    return op.heldout_cases() if heldout else op.dev_cases()


def run_op(op, heldout, card) -> dict:
    compile_s = 0.0

    def build(*inputs, **options):  # a kernel compiles when it is built, so the time spent here is compile time
        nonlocal compile_s
        start = time.perf_counter()
        fn = op.build(*inputs, **options)
        compile_s += time.perf_counter() - start
        return fn

    start = time.perf_counter()
    correctness = run_correctness(op, build, correctness_cases(op, heldout))
    performance = [run_performance(op, build, case, card, stream_bandwidth) for case in op.perf_cases]
    run_s = time.perf_counter() - start - compile_s
    return {"op": op.name, "compute_bound": op.flops is not None, "correctness": correctness,
            "performance": performance, "compile_s": compile_s, "run_s": run_s}


def print_op(report):
    correctness = report["correctness"]
    passed = sum(r["passed"] for r in correctness)
    print(f"{report['op']}: {passed}/{len(correctness)} correctness cases pass")
    for r in correctness:
        if not r["passed"]:
            print(f"  FAIL {r['case']}: {r['failure']}")
    if report["compute_bound"]:
        print(f"{'case':<48} {'us':>9} {'TFLOP/s':>7} {'SoL':>6} {'torch us':>9} {'speedup':>8}")
    else:
        print(f"{'case':<48} {'us':>9} {'GB/s':>7} {'SoL':>6} {'ceiling':>8} {'of ceil':>8} {'torch us':>9} {'speedup':>8}")
    for r in report["performance"]:
        if r["passed"] and report["compute_bound"]:
            sol = f"{r['sol']:>6.2f}" if "sol" in r else f"{'-':>6}"  # no published rate for this card
            backend = f"  torch: {r['torch_backend']}" if "torch_backend" in r else ""
            print(f"{r['case']:<48} {r['us']:>9.1f} {r['tflops']:>7.1f} {sol} {r['torch_us']:>9.1f} "
                  f"{r['speedup']:>8.2f}{backend}")
        elif r["passed"]:
            print(f"{r['case']:<48} {r['us']:>9.1f} {r['gbps']:>7.0f} {r['sol']:>6.2f} {r['ceiling_gbps']:>8.0f} "
                  f"{r['of_ceiling']:>8.2f} {r['torch_us']:>9.1f} {r['speedup']:>8.2f}")
        else:
            print(f"{r['case']:<48} FAIL {r['failure']}")


def print_summary(reports):
    """One line per op, where the time went, then every failure."""
    print(f"{'op':<14} {'correct':>9}  {'SoL':>11}  {'of ceiling':>11}  {'speedup':>11}")
    for report in reports:
        correctness, perf = report["correctness"], report["performance"]
        timed = [r for r in perf if r["passed"]]
        # a compute-bound op has no stream ceiling, and no SoL on a card that publishes no rate for it
        values = {k: [r[k] for r in timed if k in r] for k in ("sol", "of_ceiling", "speedup")}
        sol, of_ceiling, speedup = (f"{min(v):.2f}-{max(v):.2f}" if v else "-" for v in values.values())
        passed = sum(r["passed"] for r in correctness)
        print(f"{report['op']:<14} {passed:>4}/{len(correctness):<4}  {sol:>11}  {of_ceiling:>11}  {speedup:>11}")
    compile_s, run_s = sum(r["compile_s"] for r in reports), sum(r["run_s"] for r in reports)
    print(f"{compile_s:.0f} s compiling, {run_s:.0f} s checking and timing")
    for report in reports:
        for r in report["correctness"] + report["performance"]:
            if not r["passed"]:
                print(f"FAIL {report['op']} {r['case']}: {r['failure']}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("op", choices=OPS, nargs="?")
    parser.add_argument("--all", action="store_true", help="every op, with one summary line each")
    parser.add_argument("--heldout", action="store_true")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.all == (args.op is not None):
        parser.error("give one op or --all")
    names = list(OPS) if args.all else [args.op]

    card = this_card()
    reports = [run_op(OPS[name], args.heldout, card) for name in names]

    print(f"{torch.cuda.get_device_name()}, published bandwidth {card.dram_gbps:.0f} GB/s and dense TFLOP/s "
          f"{card.tflops or 'none'} (SoL is against these); copy ceiling {stream_bandwidth(1, 1):.0f} GB/s")
    if args.all:
        print_summary(reports)
    else:
        print_op(reports[0])

    if args.json:
        report = {
            "heldout": args.heldout,
            "device": torch.cuda.get_device_name(),
            "torch": torch.__version__,
            "cutlass_dsl": importlib.metadata.version("nvidia-cutlass-dsl"),
            "published_gbps": card.dram_gbps,
            "published_tflops": card.tflops,
            "copy_gbps": stream_bandwidth(1, 1),
            "ops": reports,
        }
        args.json.write_text(json.dumps(report, indent=2))

    all_passed = all(r["passed"] for report in reports for r in report["correctness"] + report["performance"])
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
