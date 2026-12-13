"""The time report that --all prints, on made-up results."""

from sol_eval.cases import Case, case_kind
from sol_eval.run import print_times

import torch


def result(kind, compile_s, s, compiled_s=None, timing_s=None):
    r = {"kind": kind, "compile_s": compile_s, "s": s}
    if compiled_s is not None:
        r |= {"compiled_s": compiled_s, "timing_s": timing_s}
    return r


def test_time_report_adds_up(capsys):
    reports = [
        {"op": "a", "correctness": [result("layouts", 1.0, 2.0)], "performance": [result("speed, contiguous", 1.0, 4.0, 1.0, 3.0)]},
        {"op": "b", "correctness": [result("layouts", 0.0, 1.0)], "performance": []},
    ]
    print_times(reports, total_s=10.0)
    lines = capsys.readouterr().out.splitlines()
    speed = next(line for line in lines if line.startswith("speed, contiguous")).split()
    # cases, compile, torch.compile, check (s less the timed calls), timing, total, share
    assert speed[2:] == ["1", "1", "1", "1", "3", "6", "60.0%"]
    layouts = next(line for line in lines if line.startswith("layouts")).split()
    assert layouts[1:] == ["2", "1", "0", "3", "0", "4", "40.0%"]
    assert next(line for line in lines if line.startswith("a ")).split()[-2:] == ["9", "90.0%"]


def test_case_kinds():
    assert case_kind(Case(63, 1021, torch.bfloat16, layouts=("row", "contiguous"))) == "layouts"
    assert case_kind(Case(63, 4096, torch.float16)) == "float contiguous, power-of-two rows"
    assert case_kind(Case(63, 1021, torch.int8)) == "float64, integer and bool"
    assert case_kind(Case(32768, 4096, torch.bfloat16, layouts=("offset",)), speed=True) == "speed, offset"
