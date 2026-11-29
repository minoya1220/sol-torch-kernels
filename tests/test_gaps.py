"""sol_eval.gaps on a made-up trace in the tables an nsys SQLite export uses."""

import sqlite3

from sol_eval.gaps import report

MS = 1_000_000


def trace():
    db = sqlite3.connect(":memory:")
    db.execute("CREATE TABLE CUPTI_ACTIVITY_KIND_KERNEL (start INTEGER, end INTEGER)")
    db.execute("CREATE TABLE CUPTI_ACTIVITY_KIND_GRAPH_TRACE (start INTEGER, end INTEGER)")
    db.execute("CREATE TABLE StringIds (id INTEGER, value TEXT)")
    db.execute("CREATE TABLE NVTX_EVENTS (start INTEGER, end INTEGER, eventType INTEGER, "
               "text TEXT, textId INTEGER, globalTid INTEGER)")
    # GPU: busy 0-10 ms, idle 10-210 ms, busy 210-220 ms (a graph), idle 220-230, busy 230-240
    db.executemany("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (?, ?)", [(0, 10 * MS), (230 * MS, 240 * MS)])
    db.execute("INSERT INTO CUPTI_ACTIVITY_KIND_GRAPH_TRACE VALUES (?, ?)", (210 * MS, 220 * MS))
    db.execute("INSERT INTO StringIds VALUES (1, 'check|add|layouts')")
    pid1, pid2 = 100 << 24, 200 << 24
    db.executemany("INSERT INTO NVTX_EVENTS VALUES (?, ?, 59, ?, ?, ?)", [
        (0, 150 * MS, "compile|add|layouts", None, pid1),          # process 1 compiles over most of the gap
        (150 * MS, 240 * MS, None, 1, pid1),                       # then checks; its name is a string id
        (50 * MS, 200 * MS, "compile|mul|layouts", None, pid2),    # process 2 also compiles, overlapping
    ])
    return db


def test_gaps_and_phases():
    out = report(trace(), min_ms=50, top=5)
    assert "1 gaps of 50 ms or more" in out           # the 10 ms gap is too short to count
    assert "idle 210.0 s" not in out
    lines = out.splitlines()
    compile_line = next(line for line in lines if line.strip().startswith("compile"))
    assert compile_line.split()[1] == "0.2"            # 10-200 ms: both processes, counted once
    check_line = next(line for line in lines if line.strip().startswith("check"))
    assert check_line.split()[1] == "0.1"              # 150-210 ms
    top = next(line for line in lines if "ms at" in line)
    assert top.split()[0] == "200" and "pid 100: compile add layouts 140 ms" in top
