"""GpuLock, which `--all --jobs N` relies on to time each case alone, across real processes."""

import multiprocessing
import time

from sol_eval.gpu_lock import GpuLock

HOLD_S = 0.4


def hold(path, mode, rounds, log):
    lock = GpuLock(path)
    for _ in range(rounds):
        with getattr(lock, mode)():
            start = time.monotonic()
            time.sleep(HOLD_S)
            log.put((mode, start, time.monotonic()))


def spans(tmp_path, plan):
    """Run one process per (mode, rounds) in plan, all at once; every hold's (mode, start, end)."""
    ctx = multiprocessing.get_context("spawn")
    log = ctx.Queue()
    procs = [ctx.Process(target=hold, args=(str(tmp_path / "lock"), mode, rounds, log)) for mode, rounds in plan]
    for p in procs:
        p.start()
    out = [log.get(timeout=60) for _, rounds in plan for _ in range(rounds)]
    for p in procs:
        p.join(timeout=60)
    return out


def overlap(a, b):
    return a[1] < b[2] and b[1] < a[2]


def test_shared_holders_run_together(tmp_path):
    a, b = spans(tmp_path, [("shared", 1), ("shared", 1)])
    assert overlap(a, b)


def test_exclusive_holder_runs_alone(tmp_path):
    out = spans(tmp_path, [("shared", 2), ("exclusive", 1), ("shared", 2)])
    (ex,) = [s for s in out if s[0] == "exclusive"]
    assert not any(overlap(ex, s) for s in out if s is not ex)


def test_exclusive_holder_is_not_starved(tmp_path):
    # two processes keep taking the lock shared, so it is never free unless new shared
    # holders wait behind the exclusive one
    out = spans(tmp_path, [("shared", 6), ("shared", 6), ("exclusive", 1)])
    (ex,) = [s for s in out if s[0] == "exclusive"]
    assert ex[1] < max(s[2] for s in out if s[0] == "shared")


def test_one_speed_case_at_a_time(tmp_path):
    a, b = spans(tmp_path, [("one_speed_case", 1), ("one_speed_case", 1)])
    assert not overlap(a, b)
