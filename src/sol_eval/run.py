"""Check and time one op, or every op, on this machine's GPU.

    python -m sol_eval.run softmax_fwd [--heldout] [--json report.json]
    python -m sol_eval.run --all [--heldout] [--json report.json]

--heldout runs the held-out cases instead of the dev cases, from seed 4 unless SOL_HELDOUT_SEED gives another.
Exits with status 1 if any case fails.
"""

import argparse
import importlib.metadata
import json
import sys
import time
from dataclasses import replace
from pathlib import Path
from statistics import mean

import torch

from sol_eval.check import check, check_graph
from sol_eval.cards import this_card
from sol_eval.fused import FUSED_OPS
from sol_eval.measure import capture, measure, sampled_sm_clock, time_graph
from sol_eval.ops import OPS as BASE_OPS
from sol_eval.stream import stream_bandwidth

OPS = BASE_OPS | FUSED_OPS  # fused.py builds on ops.py's Op, so the two tables join here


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


def run_performance(op, build, case, published_gbps, reference) -> dict:
    """Time one case. SoL is the bandwidth over the card's published bandwidth; `reference`
    gives the measured GB/s of a stream with the op's bytes read and written. An op with a
    FLOP count also gets compute SoL: its FLOP/s over SMs × the card's FLOPs per SM per clock
    × the SM clock sampled while it was timed."""
    inputs, options = make_inputs(op, case), op.options(case)
    fn = build(*inputs, **options)
    failure = check(op, fn, inputs, options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    g, copies = capture(fn, inputs, op.make_out(*inputs, **options))
    if op.flops:
        with sampled_sm_clock() as samples:
            us = time_graph(g)
    else:
        us = time_graph(g)
    failure = check_graph(op, g, copies, make_inputs(op, replace(case, seed=case.seed + 1)), options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    # torch is timed in its usual call, which allocates its own output: relu(x, out=) launches
    # relu and then a copy into out. The outputs given to measure only size the L2 rotation.
    # A backward gets the tensors torch's own forward would have saved, made here untimed.
    torch_inputs = op.torch_inputs(*inputs, **options) if op.torch_inputs else inputs
    torch_us = measure(lambda *xs, out: op.torch_call(*xs, **options), torch_inputs, op.make_out(*inputs, **options))
    compiled = (time_compiled(op, torch_inputs, options, op.make_out(*inputs, **options)) if op.compiled
                else {"compiled_us": None, "compiled_s": 0.0, "compiled_error": None})
    nbytes = op.nbytes(*inputs, **options)
    out = op.make_out(*inputs, **options)
    written = sum(t.nbytes for t in (out if isinstance(out, tuple) else (out,)))
    gbps, reference_gbps = nbytes / us / 1e3, reference(nbytes - written, written)
    result = {"case": str(case), "passed": True, "failure": None, "us": us, "gbps": gbps,
              "sol": gbps / published_gbps, "reference_gbps": reference_gbps, "of_reference": gbps / reference_gbps,
              "torch_us": torch_us, "speedup": torch_us / us, **compiled}
    if op.flops:
        sm_mhz = mean(samples)
        sms = torch.cuda.get_device_properties().multi_processor_count
        limit = sms * this_card().flops_per_sm_clock[op.instruction] * sm_mhz * 1e6
        flop_s = op.flops(*inputs, **options) / us * 1e6
        result.update(tflops=flop_s / 1e12, sm_mhz=sm_mhz, compute_sol=flop_s / limit)
    return result


def time_compiled(op, inputs, options, out) -> dict:
    """torch.compile of torch's usual call, timed like torch. It is a point of comparison only
    and never fails a case: an error is reported with the case. The first call compiles and is
    timed apart."""
    torch._dynamo.reset()  # each case compiles afresh, so no case runs into the recompile limit
    fn = torch.compile(lambda *xs: op.torch_call(*xs, **options), dynamic=False, fullgraph=True)
    start = time.perf_counter()
    try:
        fn(*inputs)
        compiled_s = time.perf_counter() - start
        return {"compiled_us": measure(lambda *xs, out: fn(*xs), inputs, out), "compiled_s": compiled_s,
                "compiled_error": None}
    except Exception as e:  # noqa: BLE001 (reported, never a failure)
        return {"compiled_us": None, "compiled_s": time.perf_counter() - start,
                "compiled_error": f"{type(e).__name__}: {e}"[:300]}


def correctness_cases(op, heldout):
    return op.heldout_cases() if heldout else op.dev_cases()


def run_op(op, heldout, published_gbps) -> dict:
    compile_s = 0.0

    def build(*inputs, **options):  # a kernel compiles when it is built, so the time spent here is compile time
        nonlocal compile_s
        start = time.perf_counter()
        fn = op.build(*inputs, **options)
        compile_s += time.perf_counter() - start
        return fn

    start = time.perf_counter()
    correctness = run_correctness(op, build, correctness_cases(op, heldout))
    performance = [run_performance(op, build, case, published_gbps, stream_bandwidth) for case in op.perf_cases]
    torch_compile_s = sum(r.get("compiled_s", 0.0) for r in performance)
    run_s = time.perf_counter() - start - compile_s - torch_compile_s
    return {"op": op.name, "note": op.note, "correctness": correctness, "performance": performance,
            "compile_s": compile_s, "torch_compile_s": torch_compile_s, "run_s": run_s}


def print_op(report):
    correctness = report["correctness"]
    passed = sum(r["passed"] for r in correctness)
    print(f"{report['op']}: {passed}/{len(correctness)} correctness cases pass")
    for r in correctness:
        if not r["passed"]:
            print(f"  FAIL {r['case']}: {r['failure']}")
    compute = any("compute_sol" in r for r in report["performance"])
    print(f"{'case':<48} {'us':>9} {'GB/s':>7} {'SoL':>6} {'ref':>8} {'of ref':>8} {'torch us':>9} {'speedup':>8} "
          f"{'compiled us':>12} {'vs compiled':>12}" + (f" {'TFLOP/s':>8} {'SM MHz':>7} {'cmp SoL':>8}" if compute else ""))
    for r in report["performance"]:
        if r["passed"]:
            compiled = (f"{r['compiled_us']:>12.1f} {r['compiled_us'] / r['us']:>12.2f}" if r["compiled_us"] is not None
                        else f"{'error' if r['compiled_error'] else 'n/a':>12} {'-':>12}")
            print(f"{r['case']:<48} {r['us']:>9.1f} {r['gbps']:>7.0f} {r['sol']:>6.2f} {r['reference_gbps']:>8.0f} "
                  f"{r['of_reference']:>8.2f} {r['torch_us']:>9.1f} {r['speedup']:>8.2f} {compiled}"
                  + (f" {r['tflops']:>8.1f} {r['sm_mhz']:>7.0f} {r['compute_sol']:>8.2f}" if "compute_sol" in r else ""))
            if r["compiled_error"]:
                print(f"  torch.compile failed: {r['compiled_error']}")
        else:
            print(f"{r['case']:<48} FAIL {r['failure']}")
    if report["note"]:
        print(f"Note: {report['note']}")


def span(values, digits=2) -> str:
    return f"{min(values):.{digits}f}-{max(values):.{digits}f}" if values else "-"


def print_summary(reports):
    """One line per op, where the time went, then every failure."""
    print(f"{'op':<22} {'correct':>9}  {'SoL':>11}  {'of reference':>12}  {'speedup':>11}  {'vs compiled':>11}  "
          f"{'compute SoL':>11}  {'SM MHz':>9}")
    for report in reports:
        correctness, perf = report["correctness"], report["performance"]
        timed = [r for r in perf if r["passed"]]
        sol, of_reference, speedup = (span([r[k] for r in timed]) for k in ("sol", "of_reference", "speedup"))
        vs_compiled = span([r["compiled_us"] / r["us"] for r in timed if r["compiled_us"] is not None])
        compute_sol = span([r["compute_sol"] for r in timed if "compute_sol" in r])
        sm_mhz = span([r["sm_mhz"] for r in timed if "sm_mhz" in r], digits=0)
        passed = sum(r["passed"] for r in correctness)
        print(f"{report['op']:<22} {passed:>4}/{len(correctness):<4}  {sol:>11}  {of_reference:>12}  {speedup:>11}  "
              f"{vs_compiled:>11}  {compute_sol:>11}  {sm_mhz:>9}")
    compile_s, run_s = sum(r["compile_s"] for r in reports), sum(r["run_s"] for r in reports)
    torch_compile_s = sum(r["torch_compile_s"] for r in reports)
    print(f"{compile_s:.0f} s compiling, {torch_compile_s:.0f} s in torch.compile, {run_s:.0f} s checking and timing")
    for report in reports:
        for r in report["correctness"] + report["performance"]:
            if not r["passed"]:
                print(f"FAIL {report['op']} {r['case']}: {r['failure']}")
            elif r.get("compiled_error"):
                print(f"torch.compile failed on {report['op']} {r['case']}: {r['compiled_error']}")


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

    published = this_card().dram_gbps
    reports = [run_op(OPS[name], args.heldout, published) for name in names]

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
