"""Check and time one op, or every op, on this machine's GPU.

    python -m sol_eval.run softmax_fwd [--heldout] [--repeats N] [--json report.json]
    python -m sol_eval.run --all [--heldout] [--repeats N] [--json report.json]

--heldout runs the held-out cases instead of the dev cases, from seed 4 unless SOL_HELDOUT_SEED gives another.
--repeats N (default 1) times each case and its reference N times, alternating: "of ref" is
then the median of the N ratios, shown with their lowest and highest. For a one-off check of a
score near 1.00; the default times once, as before.
Exits with status 1 if any case fails.
"""

import argparse
import importlib.metadata
import json
import sys
import time
from dataclasses import replace
from pathlib import Path
from statistics import mean, median

import torch

from sol_eval.check import check, check_graph
from sol_eval.cards import this_card
from sol_eval.measure import capture, measure, sampled_sm_clock, time_graph
from sol_eval.ops import OPS
from sol_eval.stream import stream_bandwidth, stream_bandwidth_now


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


def run_performance(op, build, case, published_gbps, reference, repeats=1) -> dict:
    """Time one case. SoL is the bandwidth over the card's published bandwidth; `reference`
    gives the measured GB/s of a stream with the op's bytes read and written. The op and the
    reference are timed `repeats` times, alternating: us and reference_gbps are the medians,
    of_reference the median of the per-round ratios, and with more than one, of_reference_low
    and _high the lowest and highest of them. An op with a FLOP count also gets compute SoL: its FLOP/s over SMs ×
    the card's FLOPs per SM per clock × the SM clock sampled while it was timed."""
    inputs, options = make_inputs(op, case), op.options(case)
    fn = build(*inputs, **options)
    failure = check(op, fn, inputs, options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    g, copies = capture(fn, inputs, op.make_out(*inputs, **options))
    nbytes = op.nbytes(*inputs, **options)
    out = op.make_out(*inputs, **options)
    written = sum(t.nbytes for t in (out if isinstance(out, tuple) else (out,)))
    times, references, samples = [], [], []
    for _ in range(repeats):
        if op.flops:
            with sampled_sm_clock() as round_samples:
                times.append(time_graph(g))
            samples += round_samples
        else:
            times.append(time_graph(g))
        references.append(reference(nbytes - written, written))
    ratios = [nbytes / t / 1e3 / r for t, r in zip(times, references)]
    us = median(times)
    failure = check_graph(op, g, copies, make_inputs(op, replace(case, seed=case.seed + 1)), options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    # torch is timed in its usual call, which allocates its own output: relu(x, out=) launches
    # relu and then a copy into out. The outputs given to measure only size the L2 rotation.
    torch_us = measure(lambda *xs, out: op.torch_call(*xs, **options), inputs, op.make_out(*inputs, **options))
    gbps = nbytes / us / 1e3
    result = {"case": str(case), "passed": True, "failure": None, "us": us, "gbps": gbps,
              "sol": gbps / published_gbps, "reference_gbps": median(references), "of_reference": median(ratios),
              "torch_us": torch_us, "speedup": torch_us / us}
    if repeats > 1:
        result.update(of_reference_low=min(ratios), of_reference_high=max(ratios), repeats=repeats)
    if op.flops:
        sm_mhz = mean(samples)
        sms = torch.cuda.get_device_properties().multi_processor_count
        limit = sms * this_card().flops_per_sm_clock[op.instruction] * sm_mhz * 1e6
        flop_s = op.flops(*inputs, **options) / us * 1e6
        result.update(tflops=flop_s / 1e12, sm_mhz=sm_mhz, compute_sol=flop_s / limit)
    return result


def correctness_cases(op, heldout):
    return op.heldout_cases() if heldout else op.dev_cases()


def run_op(op, heldout, published_gbps, repeats=1) -> dict:
    compile_s = 0.0

    def build(*inputs, **options):  # a kernel compiles when it is built, so the time spent here is compile time
        nonlocal compile_s
        start = time.perf_counter()
        fn = op.build(*inputs, **options)
        compile_s += time.perf_counter() - start
        return fn

    start = time.perf_counter()
    correctness = run_correctness(op, build, correctness_cases(op, heldout))
    reference = stream_bandwidth_now if repeats > 1 else stream_bandwidth
    performance = [run_performance(op, build, case, published_gbps, reference, repeats) for case in op.perf_cases]
    run_s = time.perf_counter() - start - compile_s
    return {"op": op.name, "correctness": correctness, "performance": performance,
            "compile_s": compile_s, "run_s": run_s}


def print_op(report):
    correctness = report["correctness"]
    passed = sum(r["passed"] for r in correctness)
    print(f"{report['op']}: {passed}/{len(correctness)} correctness cases pass")
    for r in correctness:
        if not r["passed"]:
            print(f"  FAIL {r['case']}: {r['failure']}")
    compute = any("compute_sol" in r for r in report["performance"])
    repeated = any(r.get("repeats", 1) > 1 for r in report["performance"])
    print(f"{'case':<48} {'us':>9} {'GB/s':>7} {'SoL':>6} {'ref':>8} {'of ref':>8}" + (f" {'range':>11}" if repeated else "")
          + f" {'torch us':>9} {'speedup':>8}"
          + (f" {'TFLOP/s':>8} {'SM MHz':>7} {'cmp SoL':>8}" if compute else ""))
    for r in report["performance"]:
        if r["passed"]:
            print(f"{r['case']:<48} {r['us']:>9.1f} {r['gbps']:>7.0f} {r['sol']:>6.2f} {r['reference_gbps']:>8.0f} "
                  + (f"{r['of_reference']:>8.3f} {r['of_reference_low']:>5.3f}-{r['of_reference_high']:<5.3f} " if repeated
                     else f"{r['of_reference']:>8.2f} ")
                  + f"{r['torch_us']:>9.1f} {r['speedup']:>8.2f}"
                  + (f" {r['tflops']:>8.1f} {r['sm_mhz']:>7.0f} {r['compute_sol']:>8.2f}" if "compute_sol" in r else ""))
        else:
            print(f"{r['case']:<48} FAIL {r['failure']}")


def print_summary(reports):
    """One line per op, where the time went, then every failure."""
    print(f"{'op':<14} {'correct':>9}  {'SoL':>11}  {'of reference':>12}  {'speedup':>11}  {'compute SoL':>11}  {'SM MHz':>9}")
    for report in reports:
        correctness, perf = report["correctness"], report["performance"]
        timed = [r for r in perf if r["passed"]]
        sol, of_reference, speedup, compute_sol = (
            f"{min(r[k] for r in timed):.2f}-{max(r[k] for r in timed):.2f}" if timed and k in timed[0] else "-"
            for k in ("sol", "of_reference", "speedup", "compute_sol"))
        sm_mhz = f"{min(r['sm_mhz'] for r in timed):.0f}-{max(r['sm_mhz'] for r in timed):.0f}" if timed and "sm_mhz" in timed[0] else "-"
        passed = sum(r["passed"] for r in correctness)
        print(f"{report['op']:<14} {passed:>4}/{len(correctness):<4}  {sol:>11}  {of_reference:>12}  {speedup:>11}  {compute_sol:>11}  {sm_mhz:>9}")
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
    parser.add_argument("--repeats", type=int, default=1, help="timings of each case and its reference")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.all == (args.op is not None):
        parser.error("give one op or --all")
    names = list(OPS) if args.all else [args.op]

    published = this_card().dram_gbps
    reports = [run_op(OPS[name], args.heldout, published, args.repeats) for name in names]

    print(f"{torch.cuda.get_device_name()}, published bandwidth {published:.0f} GB/s (SoL is against this); "
          f"copy reference {stream_bandwidth(1, 1):.0f} GB/s")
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
            "published_gbps": published,
            "copy_gbps": stream_bandwidth(1, 1),
            "ops": reports,
        }
        args.json.write_text(json.dumps(report, indent=2))

    all_passed = all(r["passed"] for report in reports for r in report["correctness"] + report["performance"])
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
