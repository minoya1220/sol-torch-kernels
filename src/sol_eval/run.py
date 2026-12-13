"""Check and time one op, or every op, on this machine's GPU.

    python -m sol_eval.run softmax_fwd [--heldout] [--json report.json]
    python -m sol_eval.run --all [--jobs N] [--heldout] [--json report.json]

--heldout runs the held-out cases instead of the dev cases, from seed 4 unless SOL_HELDOUT_SEED gives another.
--jobs N checks the correctness cases of N ops at once, in worker processes; once those have
exited, this process runs every speed case, with the card to itself. The default is 4.
--jobs 1 runs each op's correctness cases and then its speed cases, one op after another.
Exits with status 1 if any case fails.
"""

import argparse
import importlib.metadata
import json
import multiprocessing
import sys
import time
from contextlib import contextmanager
from dataclasses import replace
from pathlib import Path
from statistics import mean

import torch

from sol_eval.cards import this_card
from sol_eval.cases import all_contiguous, case_kind
from sol_eval.check import as_tuple, check, check_graph
from sol_eval.measure import capture, measure, sampled_sm_clock, time_graph
from sol_eval.ops import OPS
from sol_eval.stream import stream_bandwidth


# what this process is working on, for the profile's phase marks: the op and the kind of case
WHERE = {"op": "", "kind": ""}


@contextmanager
def phase(name):
    """An NVTX range named "phase|op|kind", which an nsys trace records on the host's timeline
    and `python -m sol_eval.gaps` reads to say what the host did while the GPU sat idle.
    Without a profiler attached the range costs next to nothing."""
    torch.cuda.nvtx.range_push(f"{name}|{WHERE['op']}|{WHERE['kind']}")
    try:
        yield
    finally:
        torch.cuda.nvtx.range_pop()


def make_inputs(op, case):
    return op.make_inputs(case, torch.Generator("cuda").manual_seed(case.seed))


def run_correctness(op, build, case) -> dict:
    with phase("inputs"):
        inputs, options = make_inputs(op, case), op.options(case)
    try:
        fn = build(*inputs, **options)
        with phase("check"):
            failure = check(op, fn, inputs, options)
    except Exception as e:  # a crash fails the case
        failure = f"{type(e).__name__}: {e}"
    return {"case": str(case), "passed": failure is None, "failure": failure}


def run_performance(op, build, case, published_gbps, reference) -> dict:
    try:
        return time_case(op, build, case, published_gbps, reference)
    except Exception as e:  # a crash fails the case, as in run_correctness, and the run goes on
        return {"case": str(case), "passed": False, "failure": f"{type(e).__name__}: {e}"}


def time_case(op, build, case, published_gbps, reference) -> dict:
    """Time one case. SoL is the bandwidth over the card's published bandwidth; `reference`
    gives the measured GB/s of a stream with the op's bytes read and written. An op with a
    FLOP count also gets compute SoL: its FLOP/s over SMs × the card's FLOPs per SM per clock
    × the SM clock sampled while it was timed."""
    with phase("inputs"):
        inputs, options = make_inputs(op, case), op.options(case)
    fn = build(*inputs, **options)
    with phase("check"):
        failure = check(op, fn, inputs, options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    # torch.compile is a point of comparison, taken on the contiguous speed cases only
    with phase("torch.compile"):
        compiled = compile_torch(op, inputs, options) if all_contiguous(case) else NOT_COMPILED
    start = time.perf_counter()
    with phase("timing"):
        g, copies = capture(fn, inputs, op.make_out(*inputs, **options))
        if op.flops:
            with sampled_sm_clock() as samples:
                us = time_graph(g)
        else:
            us = time_graph(g)
    timing_s = time.perf_counter() - start
    with phase("graph check"):
        failure = check_graph(op, g, copies, make_inputs(op, replace(case, seed=case.seed + 1)), options)
    if failure:
        return {"case": str(case), "passed": False, "failure": failure}
    del g, copies
    start = time.perf_counter()
    with phase("timing"):
        # torch is timed in its usual call, which allocates its own output: relu(x, out=) launches
        # relu and then a copy into out. The outputs given to measure only size the L2 rotation.
        torch_us = measure(lambda *xs, out: op.torch_call(*xs, **options), inputs, op.make_out(*inputs, **options))
        compiled = time_compiled(op, inputs, options, compiled)
    timing_s += time.perf_counter() - start
    nbytes = op.nbytes(*inputs, **options)
    written = sum(t.nbytes for t in as_tuple(op.make_out(*inputs, **options)))
    with phase("reference"):  # measured once per read/write ratio, then cached
        reference_gbps = reference(nbytes - written, written)
    gbps = nbytes / us / 1e3
    result = {"case": str(case), "passed": True, "failure": None, "us": us, "gbps": gbps,
              "sol": gbps / published_gbps, "reference_gbps": reference_gbps, "of_reference": gbps / reference_gbps,
              "torch_us": torch_us, "speedup": torch_us / us, **compiled, "timing_s": timing_s}
    if op.flops:
        sm_mhz = mean(samples)
        sms = torch.cuda.get_device_properties().multi_processor_count
        limit = sms * this_card().flops_per_sm_clock[op.instruction] * sm_mhz * 1e6
        flop_s = op.flops(*inputs, **options) / us * 1e6
        result.update(tflops=flop_s / 1e12, sm_mhz=sm_mhz, compute_sol=flop_s / limit)
    return result


NOT_COMPILED = {"fn": None, "compiled_s": 0.0, "compiled_error": None}


def compile_torch(op, inputs, options) -> dict:
    """torch.compile of torch's usual call, for comparison only: it never fails a case.
    Compiled for these shapes and strides (dynamic=False) and as one graph (fullgraph=True),
    so a part dynamo cannot trace is an error rather than a silent fall back to eager. The
    first call compiles; its time is reported apart and not timed."""
    torch._dynamo.reset()  # each case compiles afresh, so no case runs into the recompile limit
    compiled = torch.compile(op.torch_call, dynamic=False, fullgraph=True)
    start = time.perf_counter()
    try:
        compiled(*inputs, **options)
        torch.cuda.synchronize()
    except Exception as e:
        return {"fn": None, "compiled_s": time.perf_counter() - start, "compiled_error": f"{type(e).__name__}: {e}"}
    return {"fn": compiled, "compiled_s": time.perf_counter() - start, "compiled_error": None}


def time_compiled(op, inputs, options, compiled) -> dict:
    """The compiled call, timed like torch. An error in timing or capture is reported like
    one in compiling."""
    compiled = dict(compiled)
    fn = compiled.pop("fn")
    if fn is None:
        return {"compiled_us": None, **compiled}
    try:
        return {"compiled_us": measure(lambda *xs, out: fn(*xs, **options), inputs, op.make_out(*inputs, **options)), **compiled}
    except Exception as e:
        return {"compiled_us": None, "compiled_s": compiled["compiled_s"], "compiled_error": f"{type(e).__name__}: {e}"}


def correctness_cases(op, heldout):
    return op.heldout_cases() if heldout else op.dev_cases()


def run_op(op, heldout, published_gbps, *, correctness=True, speed=True) -> dict:
    """The op's report: its correctness cases, its speed cases, or both."""
    compile_s = 0.0

    def build(*inputs, **options):  # a kernel compiles when it is built, so the time spent here is compile time
        nonlocal compile_s
        start = time.perf_counter()
        with phase("compile"):
            fn = op.build(*inputs, **options)
        compile_s += time.perf_counter() - start
        return fn

    def timed(run, case) -> dict:
        """run's result for the case, with the case's kind and its time: compiling the
        kernel, torch.compile's first call, and the rest ("s"), which for a speed case
        includes the timed calls ("timing_s")."""
        nonlocal compile_s
        before, start = compile_s, time.perf_counter()
        WHERE["kind"] = case_kind(case, speed=run is run_performance)
        r = run(op, build, case) if run is run_correctness else run(op, build, case, published_gbps, stream_bandwidth)
        r["kind"] = WHERE["kind"]
        r["compile_s"] = compile_s - before
        r["s"] = time.perf_counter() - start - r["compile_s"] - r.get("compiled_s", 0.0)
        return r

    WHERE.update(op=op.name, kind="")
    start = time.perf_counter()
    with phase("cases"):
        cases = correctness_cases(op, heldout) if correctness else []
    correctness = [timed(run_correctness, case) for case in cases]
    performance = [timed(run_performance, case) for case in op.perf_cases] if speed else []
    torch_compile_s = sum(r.get("compiled_s", 0.0) for r in performance)
    run_s = time.perf_counter() - start - compile_s - torch_compile_s
    return {"op": op.name, "correctness": correctness, "performance": performance,
            "compile_s": compile_s, "torch_compile_s": torch_compile_s, "run_s": run_s}


def check_op(args) -> dict:
    """In a worker: the op's correctness cases only."""
    name, heldout = args
    return run_op(OPS[name], heldout, published_gbps=None, speed=False)


def run_ops(names, heldout, published_gbps, jobs) -> list[dict]:
    """Each op's report, in the order of names. With jobs > 1, the correctness cases of that
    many ops run at once, in worker processes. Only once every worker has exited, and freed
    its GPU memory, does this process run the speed cases: one alone can take nearly all of a
    16 GiB card, and it is timed with no other process on the GPU or a CPU core."""
    if jobs == 1:
        return [run_op(OPS[name], heldout, published_gbps) for name in names]
    # spawn, not fork: a forked child cannot use the CUDA context its parent made. The phase
    # marks this process's wait, which gaps would otherwise report as time in no range.
    with phase("workers"), multiprocessing.get_context("spawn").Pool(jobs) as pool:
        checked = pool.map(check_op, [(name, heldout) for name in names], chunksize=1)
        pool.close()
        pool.join()
    reports = []
    for c in checked:
        timed = run_op(OPS[c["op"]], heldout, published_gbps, correctness=False)
        reports.append({"op": c["op"], "correctness": c["correctness"], "performance": timed["performance"],
                        **{k: c[k] + timed[k] for k in ("compile_s", "torch_compile_s", "run_s")}})
    return reports


def print_op(report):
    correctness = report["correctness"]
    passed = sum(r["passed"] for r in correctness)
    print(f"{report['op']}: {passed}/{len(correctness)} correctness cases pass")
    for r in correctness:
        if not r["passed"]:
            print(f"  FAIL {r['case']}: {r['failure']}")
    compute = any("compute_sol" in r for r in report["performance"])
    print(f"{'case':<48} {'us':>9} {'GB/s':>7} {'SoL':>6} {'ref':>8} {'of ref':>8} {'torch us':>9} {'speedup':>8}"
          f" {'compiled us':>12}" + (f" {'TFLOP/s':>8} {'SM MHz':>7} {'cmp SoL':>8}" if compute else ""))
    for r in report["performance"]:
        if r["passed"]:
            if r["compiled_us"] is not None:
                compiled = f"{r['compiled_us']:>12.1f}"
            else:
                compiled = f"{'error' if r['compiled_error'] else '-':>12}"
            print(f"{r['case']:<48} {r['us']:>9.1f} {r['gbps']:>7.0f} {r['sol']:>6.2f} {r['reference_gbps']:>8.0f} "
                  f"{r['of_reference']:>8.2f} {r['torch_us']:>9.1f} {r['speedup']:>8.2f} {compiled}"
                  + (f" {r['tflops']:>8.1f} {r['sm_mhz']:>7.0f} {r['compute_sol']:>8.2f}" if "compute_sol" in r else ""))
        else:
            print(f"{r['case']:<48} FAIL {r['failure']}")
    for r in report["performance"]:
        if r.get("compiled_error"):
            print(f"  torch.compile failed on {r['case']}: {r['compiled_error']}")


def print_summary(reports, wall_s, jobs):
    """One line per op, where the time went, then every failure. "vs compiled" is the
    speedup over torch.compile's call."""
    print(f"{'op':<28} {'correct':>9}  {'SoL':>11}  {'of reference':>12}  {'speedup':>11}  {'vs compiled':>11}  "
          f"{'compute SoL':>11}  {'SM MHz':>9}")

    def span(values, digits=2):
        return f"{min(values):.{digits}f}-{max(values):.{digits}f}" if values else "-"

    for report in reports:
        correctness, perf = report["correctness"], report["performance"]
        timed = [r for r in perf if r["passed"]]
        sol, of_reference, speedup, compute_sol = (span([r[k] for r in timed if k in r])
                                                   for k in ("sol", "of_reference", "speedup", "compute_sol"))
        vs_compiled = span([r["compiled_us"] / r["us"] for r in timed if r["compiled_us"] is not None])
        sm_mhz = span([r["sm_mhz"] for r in timed if "sm_mhz" in r], digits=0)
        passed = sum(r["passed"] for r in correctness)
        print(f"{report['op']:<28} {passed:>4}/{len(correctness):<4}  {sol:>11}  {of_reference:>12}  {speedup:>11}  "
              f"{vs_compiled:>11}  {compute_sol:>11}  {sm_mhz:>9}")
    compile_s, run_s = sum(r["compile_s"] for r in reports), sum(r["run_s"] for r in reports)
    torch_compile_s = sum(r["torch_compile_s"] for r in reports)
    print(f"{compile_s:.0f} s compiling, {torch_compile_s:.0f} s in torch.compile, {run_s:.0f} s checking and timing")
    # with several jobs, the three above add up the time of every process
    print(f"{wall_s:.0f} s from start to end, with {jobs} {'job' if jobs == 1 else 'jobs'}")
    print_times(reports, compile_s + torch_compile_s + run_s)
    for report in reports:
        for r in report["correctness"] + report["performance"]:
            if not r["passed"]:
                print(f"FAIL {report['op']} {r['case']}: {r['failure']}")
            elif r.get("compiled_error"):
                print(f"torch.compile failed on {report['op']} {r['case']}: {r['compiled_error']}")


def print_times(reports, total_s, top=15):
    """Where the time went: by kind of case over every op, then the slowest ops. "check" is
    everything but compiling and the timed calls: making inputs, references and checks."""
    def split(results):
        k = sum(r["compile_s"] for r in results)
        c = sum(r.get("compiled_s", 0.0) for r in results)
        t = sum(r.get("timing_s", 0.0) for r in results)
        return k, c, sum(r["s"] for r in results) - t, t

    def line(name, n, parts):
        print(f"{name:<36} {n:>6} " + " ".join(f"{x:>9.0f}" for x in parts) +
              f" {sum(parts):>9.0f} {100 * sum(parts) / total_s:>5.1f}%")

    header = f"{'cases':>6} {'compile':>9} {'t.compile':>9} {'check':>9} {'timing':>9} {'total s':>9} {'share':>6}"
    kinds = {}
    for report in reports:
        for r in report["correctness"] + report["performance"]:
            kinds.setdefault(r["kind"], []).append(r)
    print(f"{'time by kind of case':<36} {header}")
    for kind, results in sorted(kinds.items(), key=lambda kv: -sum(split(kv[1]))):
        line(kind, len(results), split(results))
    rows = [(report["op"], report["correctness"] + report["performance"]) for report in reports]
    rows.sort(key=lambda row: -sum(split(row[1])))
    print(f"{f'slowest {top} ops':<36} {header}")
    for name, results in rows[:top]:
        line(name, len(results), split(results))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("op", choices=OPS, nargs="?")
    parser.add_argument("--all", action="store_true", help="every op, with one summary line each")
    parser.add_argument("--jobs", type=int, default=4, help="ops to check at once (default 4)")
    parser.add_argument("--heldout", action="store_true")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.all == (args.op is not None):
        parser.error("give one op or --all")
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    names = list(OPS) if args.all else [args.op]

    start = time.perf_counter()
    published = this_card().dram_gbps
    reports = run_ops(names, args.heldout, published, min(args.jobs, len(names)))
    wall_s = time.perf_counter() - start

    print(f"{torch.cuda.get_device_name()}, published bandwidth {published:.0f} GB/s (SoL is against this); "
          f"copy reference {stream_bandwidth(1, 1):.0f} GB/s")
    if args.all:
        print_summary(reports, wall_s, min(args.jobs, len(names)))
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
            "jobs": min(args.jobs, len(names)),
            "wall_s": wall_s,
            "ops": reports,
        }
        args.json.write_text(json.dumps(report, indent=2))

    all_passed = all(r["passed"] for report in reports for r in report["correctness"] + report["performance"])
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
