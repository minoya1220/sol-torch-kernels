"""Where the GPU sat idle during a run, and what the host was doing then.

    nsys profile --trace=cuda,nvtx --sample=none --cpuctxsw=none -o run \\
        python -m sol_eval.run --all --jobs 4 --json report.json
    nsys export --type=sqlite -o run.sqlite run.nsys-rep
    python -m sol_eval.gaps run.sqlite [--min-ms 50] [--top 30]

The GPU is busy while any kernel, copy, memset or graph runs, from any process. A gap is a
stretch of at least --min-ms with none. The harness marks what each process is doing with
NVTX ranges named "phase|op|kind" (see `phase` in run.py): cases, inputs, compile, check,
torch.compile, timing, graph check, reference. Time in no range is start-up, imports, or Python
between phases.

"By phase" gives, for each phase, the idle time during which at least one process was in
it. With several processes these add up to more than the idle time."""

import argparse
import bisect
import sqlite3
from collections import defaultdict

ACTIVITY_TABLES = ("CUPTI_ACTIVITY_KIND_KERNEL", "CUPTI_ACTIVITY_KIND_MEMCPY",
                   "CUPTI_ACTIVITY_KIND_MEMSET", "CUPTI_ACTIVITY_KIND_GRAPH_TRACE")
NVTX_PUSH_POP = 59
NO_RANGE = "no range|-|-"


def gpu_busy(db) -> list[tuple[int, int]]:
    """The union of every GPU activity interval, sorted, in ns."""
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type = 'table'")}
    spans = []
    for t in ACTIVITY_TABLES:
        if t in tables:
            spans += db.execute(f"SELECT start, end FROM {t} WHERE end > start").fetchall()
    spans.sort()
    busy = []
    for a, b in spans:
        if busy and a <= busy[-1][1]:
            busy[-1] = (busy[-1][0], max(busy[-1][1], b))
        else:
            busy.append((a, b))
    return busy


def host_segments(db) -> dict[int, list[tuple[int, int, str]]]:
    """Per process, its timeline cut into pieces, each labeled with the innermost NVTX range
    open over it, or NO_RANGE, from its first mark to its last."""
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type = 'table'")}
    text = "COALESCE(e.text, s.value)" if "StringIds" in tables else "e.text"
    join = "LEFT JOIN StringIds s ON s.id = e.textId" if "StringIds" in tables else ""
    rows = db.execute(f"SELECT e.start, e.end, {text}, e.globalTid FROM NVTX_EVENTS e {join} "
                      f"WHERE e.eventType = ? AND e.end IS NOT NULL", (NVTX_PUSH_POP,)).fetchall()
    by_pid = defaultdict(list)
    for start, end, label, tid in rows:
        by_pid[(tid >> 24) & 0xFFFFFF].append((start, end, label or NO_RANGE))
    segments = {}
    for pid, ranges in by_pid.items():
        # push/pop ranges nest, so at any moment the innermost open range is the latest started
        events = sorted([(s, 1, i) for i, (s, e, _) in enumerate(ranges)] +
                        [(e, 0, i) for i, (s, e, _) in enumerate(ranges)])
        open_, segs, last = [], [], None
        for t, is_start, i in events:
            if last is not None and t > last:
                segs.append((last, t, ranges[open_[-1]][2] if open_ else NO_RANGE))
            if is_start:
                open_.append(i)
            else:
                open_.remove(i)
            last = t
        segments[pid] = segs
    return segments


def overlaps(segs, starts, a, b):
    """(label, ns) for each piece of segs within [a, b)."""
    i = max(bisect.bisect_right(starts, a) - 1, 0)
    while i < len(segs) and segs[i][0] < b:
        s, e, label = segs[i]
        if e > a:
            yield label, min(e, b) - max(s, a)
        i += 1


def union_ns(intervals) -> int:
    covered, end = 0, None
    for s, e in sorted(intervals):
        if end is None or s >= end:
            covered, end = covered + e - s, e
        elif e > end:
            covered, end = covered + e - end, e
    return covered


def find_gaps(busy, min_ns):
    return [(a[1], b[0]) for a, b in zip(busy, busy[1:]) if b[0] - a[1] >= min_ns]


def report(db, min_ms=50.0, top=30) -> str:
    busy = gpu_busy(db)
    if not busy:
        return "no GPU activity in this trace"
    segments = host_segments(db)
    starts = {pid: [s for s, _, _ in segs] for pid, segs in segments.items()}
    span = busy[-1][1] - busy[0][0]
    busy_ns = sum(b - a for a, b in busy)
    gaps = find_gaps(busy, min_ms * 1e6)
    gap_ns = sum(b - a for a, b in gaps)
    lines = [f"GPU timeline {span / 1e9:.1f} s: busy {busy_ns / 1e9:.1f} s, idle {(span - busy_ns) / 1e9:.1f} s, "
             f"of which {gap_ns / 1e9:.1f} s in {len(gaps)} gaps of {min_ms:g} ms or more"]

    by_phase = defaultdict(int)  # idle ns during which at least one process was in the phase
    details = []
    for a, b in gaps:
        per_pid = {}
        intervals = defaultdict(list)  # phase: its pieces within the gap, from every process
        for pid, segs in segments.items():
            labels = defaultdict(int)
            for label, ns in overlaps(segs, starts[pid], a, b):
                labels[label] += ns
            if labels:
                per_pid[pid] = labels
            for s, e, label in segs[max(bisect.bisect_right(starts[pid], a) - 1, 0):]:
                if s >= b:
                    break
                if e > a:
                    intervals[label.split("|")[0]].append((max(s, a), min(e, b)))
        for name, ivs in intervals.items():  # the union of a phase's pieces counts overlapping processes once
            by_phase[name] += union_ns(ivs)
        in_phase = [iv for name, ivs in intervals.items() if name != NO_RANGE.split("|")[0] for iv in ivs]
        by_phase["(no process in a phase)"] += (b - a) - union_ns(in_phase)
        details.append((b - a, a, per_pid))

    lines.append("idle time in those gaps, by what a process was doing (with several processes, these overlap):")
    for name, ns in sorted(by_phase.items(), key=lambda kv: -kv[1]):
        lines.append(f"  {name:<24} {ns / 1e9:>9.1f} s {100 * ns / max(gap_ns, 1):>6.1f}%")
    lines.append(f"top {top} gaps (start is seconds from the first GPU work):")
    for ns, a, per_pid in sorted(details, reverse=True)[:top]:
        doing = []
        for pid, labels in sorted(per_pid.items()):
            for label, t in sorted(labels.items(), key=lambda kv: -kv[1])[:2]:
                name, op, kind = (label.split("|") + ["-", "-"])[:3]
                doing.append(f"pid {pid}: {name} {op} {kind} {t / 1e6:.0f} ms")
        lines.append(f"  {ns / 1e6:>8.0f} ms at {(a - busy[0][0]) / 1e9:>7.1f} s: " + "; ".join(doing))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("trace", help="the SQLite export of an nsys trace")
    parser.add_argument("--min-ms", type=float, default=50.0, help="shortest gap to count (default 50)")
    parser.add_argument("--top", type=int, default=30, help="gaps to list (default 30)")
    args = parser.parse_args()
    with sqlite3.connect(args.trace) as db:
        print(report(db, args.min_ms, args.top))


if __name__ == "__main__":
    main()
