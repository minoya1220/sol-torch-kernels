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
from sol_eval.measure import capture, ceiling_gbps, ceiling_tflops, measure, peak_flops_per_sm_clock, time_graph
from sol_eval.ops import OPS
from sol_eval.reference import reference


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


def run_performance(op, build, case, peaks) -> dict:
    """The ceiling is taken at the clock the kernel ran at: the memory bus at its memory clock
    for a memory-bound op, and peaks["flops_per_sm_clock"] at its SM clock for a
    compute-bound one. ref_sol is the reference microbenchmark's time for the op's FLOPs and
    bytes over the kernel's; each runs at the clocks its own load brings."""
    inputs, options = make_inputs(op, case), op.options(case)
    fn = build(*inputs, **options)
    failure = check(op, fn, inputs, options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    g, copies = capture(fn, inputs, op.make_out(*inputs))
    us, clocks = time_graph(g)
    failure = check_graph(op, g, copies, make_inputs(op, replace(case, seed=case.seed + 1)), options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    # torch is timed in its usual call, which allocates its own output: relu(x, out=) launches
    # relu and then a copy into out. The outputs given to measure only size the L2 rotation.
    torch_us, torch_clocks = measure(lambda *xs, out: op.torch_call(*xs, **options), inputs, op.make_out(*inputs))
    result = {"case": str(case), "passed": True, "failure": None, "us": us,
              "sm_mhz": clocks.sm_mhz, "mem_mhz": clocks.mem_mhz, "torch_us": torch_us,
              "torch_sm_mhz": torch_clocks.sm_mhz, "torch_mem_mhz": torch_clocks.mem_mhz, "speedup": torch_us / us}
    reads, writes = sum(x.nbytes for x in inputs), op.make_out(*inputs).nbytes
    flops = op.flops(*inputs, **options) if op.flops else 0
    result["gbps"] = (reads + writes) / us / 1e3
    memory_us = (reads + writes) / ceiling_gbps(clocks.mem_mhz) / 1e3
    if op.flops:
        # The roofline: the op can take no less than its FLOPs at the compute ceiling, nor its
        # bytes at the memory ceiling. A matrix times a vector does 2 FLOPs per element of the
        # matrix it reads, so the bytes bound it; a square matmul, the FLOPs.
        result["tflops"] = flops / us / 1e6
        compute_us = flops / ceiling_tflops(peaks["flops_per_sm_clock"], clocks.sm_mhz) / 1e6
        result["bound"] = "compute" if compute_us >= memory_us else "memory"
        result["sol"] = max(compute_us, memory_us) / us
    else:
        assert reads + writes == op.nbytes(*inputs)
        result["sol"] = memory_us / us
    result["reference"] = reference(flops, reads, writes)
    result["ref_sol"] = result["reference"]["us"] / us
    if op.torch_backend:
        result["torch_backend"] = op.torch_backend(*inputs, **options)
    return result | time_compiled(op, inputs, options)


def time_compiled(op, inputs, options) -> dict:
    """torch.compile of torch's usual call, timed like torch, for comparison only: it never
    fails a case. Compiled for these shapes and strides (dynamic=False) and as one graph
    (fullgraph=True), so a part dynamo cannot trace is an error rather than a silent fall
    back to eager. The first call compiles; its time is reported apart and not timed."""
    torch._dynamo.reset()  # each case compiles afresh, so no case runs into the recompile limit
    compiled = torch.compile(lambda *xs: op.torch_call(*xs, **options), dynamic=False, fullgraph=True)
    start = time.perf_counter()
    compiled_s = None
    try:
        compiled(*inputs)
        torch.cuda.synchronize()
        compiled_s = time.perf_counter() - start
        # an error here, in timing or capture, is reported like one in compiling
        compiled_us, _ = measure(lambda *xs, out: compiled(*xs), inputs, op.make_out(*inputs))
    except Exception as e:
        return {"compiled_us": None, "compiled_s": compiled_s or time.perf_counter() - start,
                "compiled_error": f"{type(e).__name__}: {e}"}
    return {"compiled_us": compiled_us, "compiled_s": compiled_s, "compiled_error": None}


def correctness_cases(op, heldout):
    return op.heldout_cases() if heldout else op.dev_cases()


def run_op(op, heldout, peaks) -> dict:
    compile_s = 0.0

    def build(*inputs, **options):  # a kernel compiles when it is built, so the time spent here is compile time
        nonlocal compile_s
        start = time.perf_counter()
        fn = op.build(*inputs, **options)
        compile_s += time.perf_counter() - start
        return fn

    start = time.perf_counter()
    correctness = run_correctness(op, build, correctness_cases(op, heldout))
    performance = [run_performance(op, build, case, peaks) for case in op.perf_cases]
    torch_compile_s = sum(r.get("compiled_s", 0.0) for r in performance)
    run_s = time.perf_counter() - start - compile_s - torch_compile_s
    return {"op": op.name, "compute_bound": op.flops is not None, "correctness": correctness,
            "performance": performance, "compile_s": compile_s, "torch_compile_s": torch_compile_s, "run_s": run_s}


def print_op(report):
    correctness = report["correctness"]
    passed = sum(r["passed"] for r in correctness)
    print(f"{report['op']}: {passed}/{len(correctness)} correctness cases pass")
    for r in correctness:
        if not r["passed"]:
            print(f"  FAIL {r['case']}: {r['failure']}")
    unit, key, digits = ("TFLOP/s", "tflops", 1) if report["compute_bound"] else ("GB/s", "gbps", 0)
    print(f"{'case':<48} {'us':>9} {unit:>7} {'SoL':>6} {'ref':>6} {'MHz':>5} {'torch us':>9} {'speedup':>8} "
          f"{'compiled us':>12}")
    for r in report["performance"]:
        if r["passed"]:
            # the clock that bounds the case: SM for compute-bound, memory for memory-bound
            clock = "sm_mhz" if r.get("bound") == "compute" else "mem_mhz"
            backend = f"  torch: {r['torch_backend']}" if "torch_backend" in r else ""
            bound = "  memory-bound" if r.get("bound") == "memory" else ""
            compiled = f"{r['compiled_us']:>12.1f}" if r["compiled_us"] is not None else f"{'error':>12}"
            print(f"{r['case']:<48} {r['us']:>9.1f} {r[key]:>7.{digits}f} {r['sol']:>6.2f} {r['ref_sol']:>6.2f} {r[clock]:>5.0f} {r['torch_us']:>9.1f} "
                  f"{r['speedup']:>8.2f} {compiled}{backend}{bound}")
        else:
            print(f"{r['case']:<48} FAIL {r['failure']}")
    for r in report["performance"]:
        if r.get("compiled_error"):
            print(f"  torch.compile failed on {r['case']}: {r['compiled_error']}")


def print_summary(reports):
    """One line per op, where the time went, then every failure."""
    print(f"{'op':<18} {'correct':>9}  {'SoL':>11}  {'ref':>11}  {'speedup':>11}  {'vs compiled':>11}")
    for report in reports:
        correctness, perf = report["correctness"], report["performance"]
        timed = [r for r in perf if r["passed"]]

        def span(key):
            return f"{min(r[key] for r in timed):.2f}-{max(r[key] for r in timed):.2f}" if timed else "-"

        passed = sum(r["passed"] for r in correctness)
        # the speedup over torch.compile's call
        vs = [r["compiled_us"] / r["us"] for r in timed if r["compiled_us"] is not None]
        vs_compiled = f"{min(vs):.2f}-{max(vs):.2f}" if vs else "-"
        print(f"{report['op']:<18} {passed:>4}/{len(correctness):<4}  {span('sol'):>11}  {span('ref_sol'):>11}  "
              f"{span('speedup'):>11}  {vs_compiled:>11}")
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

    bus_bits = torch.cuda.get_device_properties(torch.cuda.current_device()).memory_bus_width
    peaks = {"memory_bus_bits": bus_bits}
    if any(OPS[name].flops for name in names):
        rate, mma_clocks = peak_flops_per_sm_clock()
        peaks |= {"flops_per_sm_clock": rate, "mma_sm_mhz": mma_clocks.sm_mhz}
    reports = [run_op(OPS[name], args.heldout, peaks) for name in names]

    print(f"{torch.cuda.get_device_name()}, {bus_bits}-bit memory bus", end="")
    print(f", bf16 mma.sync {rate:.0f} FLOP/SM/clock at SM clock {mma_clocks.sm_mhz:.0f} MHz"
          if "flops_per_sm_clock" in peaks else "")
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
            "peaks": peaks,
            "ops": reports,
        }
        args.json.write_text(json.dumps(report, indent=2))

    all_passed = all(r["passed"] for report in reports for r in report["correctness"] + report["performance"])
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
