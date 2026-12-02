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
from sol_eval.measure import capture, ceiling_tflops, measure, peak_flops_per_sm_clock, time_graph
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
    instruction it uses, left out where the card has none. `ceiling` gives the measured
    ceiling, never SoL: for a memory-bound op the GB/s of a stream with its bytes read and
    written, ceiling(read, written), and for a compute-bound one the TFLOP/s of the mma.sync
    loop at the SM clock the case ran at, ceiling(sm_mhz)."""
    inputs, options = make_inputs(op, case), op.options(case)
    fn = build(*inputs, **options)
    failure = check(op, fn, inputs, options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    g, copies = capture(fn, inputs, op.make_out(*inputs, **options))
    us, clocks = time_graph(g)
    failure = check_graph(op, g, copies, make_inputs(op, replace(case, seed=case.seed + 1)), options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    # torch is timed in its usual call, which allocates its own output: relu(x, out=) launches
    # relu and then a copy into out. The outputs given to measure only size the L2 rotation.
    torch_us, torch_clocks = measure(lambda *xs, out: op.torch_call(*xs, **options), inputs,
                                     op.make_out(*inputs, **options))
    result = {"case": str(case), "passed": True, "failure": None, "us": us,
              "sm_mhz": clocks.sm_mhz, "mem_mhz": clocks.mem_mhz, "torch_us": torch_us,
              "torch_sm_mhz": torch_clocks.sm_mhz, "torch_mem_mhz": torch_clocks.mem_mhz, "speedup": torch_us / us}
    if op.flops:
        result["tflops"] = op.flops(*inputs, **options) / us / 1e6
        if op.instruction(*inputs) in card.tflops:
            result["sol"] = result["tflops"] / card.tflops[op.instruction(*inputs)]
        result["ceiling_tflops"] = ceiling(clocks.sm_mhz)
        result["of_ceiling"] = result["tflops"] / result["ceiling_tflops"]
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


def run_op(op, heldout, card, mma_rate) -> dict:
    """mma_rate is the mma.sync loop's FLOPs per SM per clock, for a compute-bound op's ceiling."""
    compile_s = 0.0

    def build(*inputs, **options):  # a kernel compiles when it is built, so the time spent here is compile time
        nonlocal compile_s
        start = time.perf_counter()
        fn = op.build(*inputs, **options)
        compile_s += time.perf_counter() - start
        return fn

    start = time.perf_counter()
    correctness = run_correctness(op, build, correctness_cases(op, heldout))
    ceiling = (lambda sm_mhz: ceiling_tflops(mma_rate, sm_mhz)) if op.flops else stream_bandwidth
    performance = [run_performance(op, build, case, card, ceiling) for case in op.perf_cases]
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
    # a compute-bound op runs at the SM clock, a memory-bound one at the memory clock
    unit, rate, ceiling, clock = (("TFLOP/s", "tflops", "ceiling_tflops", "sm_mhz") if report["compute_bound"]
                                  else ("GB/s", "gbps", "ceiling_gbps", "mem_mhz"))
    print(f"{'case':<48} {'us':>9} {unit:>7} {'SoL':>6} {'MHz':>5} {'ceiling':>8} {'of ceil':>8} {'torch us':>9} "
          f"{'speedup':>8}")
    for r in report["performance"]:
        if r["passed"]:
            sol = f"{r['sol']:>6.2f}" if "sol" in r else f"{'-':>6}"  # the card publishes no rate for it
            backend = f"  torch: {r['torch_backend']}" if "torch_backend" in r else ""
            print(f"{r['case']:<48} {r['us']:>9.1f} {r[rate]:>7.1f} {sol} {r[clock]:>5.0f} {r[ceiling]:>8.1f} "
                  f"{r['of_ceiling']:>8.2f} {r['torch_us']:>9.1f} {r['speedup']:>8.2f}{backend}")
        else:
            print(f"{r['case']:<48} FAIL {r['failure']}")


def print_summary(reports):
    """One line per op, where the time went, then every failure."""
    print(f"{'op':<14} {'correct':>9}  {'SoL':>11}  {'of ceiling':>11}  {'speedup':>11}")
    for report in reports:
        correctness, perf = report["correctness"], report["performance"]
        timed = [r for r in perf if r["passed"]]
        # a compute-bound op has no SoL on a card that publishes no rate for its instruction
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
    rate = mma_clocks = None
    if any(OPS[name].flops for name in names):
        rate, mma_clocks = peak_flops_per_sm_clock()
    reports = [run_op(OPS[name], args.heldout, card, rate) for name in names]

    print(f"{torch.cuda.get_device_name()}, published bandwidth {card.dram_gbps:.0f} GB/s and dense TFLOP/s "
          f"{card.tflops or 'none'} (SoL is against these); copy ceiling {stream_bandwidth(1, 1):.0f} GB/s", end="")
    print(f"; bf16 mma.sync {rate:.0f} FLOP/SM/clock at SM clock {mma_clocks.sm_mhz:.0f} MHz" if rate else "")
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
            "mma_flops_per_sm_clock": rate,
            "mma_sm_mhz": mma_clocks.sm_mhz if mma_clocks else None,
            "copy_gbps": stream_bandwidth(1, 1),
            "ops": reports,
        }
        args.json.write_text(json.dumps(report, indent=2))

    all_passed = all(r["passed"] for report in reports for r in report["correctness"] + report["performance"])
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
