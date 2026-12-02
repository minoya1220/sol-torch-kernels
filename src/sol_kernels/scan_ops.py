"""Torch scans written as states and combine functions for scan_builder.

Each entry gives the parts of its state, the identity state, how one element is folded in, how
the state of a stretch merges with the state of the stretch after it, how a state turns into the
values stored, and torch's call. Every function takes and returns DSL values: Float32 for values,
Int32 for indices and counts. sol_eval.ops turns each entry into an op the harness checks and
times.
"""

from collections.abc import Callable
from dataclasses import dataclass

import cutlass
import torch
from cutlass import Float32, Int32

from sol_kernels.reduction_ops import lse_combine, lse_update, select

INF = float("inf")


@dataclass(frozen=True)
class ScanOp:
    name: str
    state: tuple         # the DSL type of each part of the state
    init: Callable       # () -> the state that combine leaves unchanged
    update: Callable     # (state, xs, i) -> the state with element i of the line folded in
    combine: Callable    # (earlier, later) -> the state of both stretches
    finish: Callable     # state -> the values stored at the element
    torch_call: Callable  # (*inputs, **options) -> torch's result
    compact: bool = False  # store input 0 where input 1 is set, at the count before it (masked_select)


def first(s):
    return (s[0],)


# cummax and cummin with their index, as torch picks them: the later element wins a tie, a NaN
# wins over any number, and a later NaN over an earlier one. The state is (value, index); the
# identity has index -1 and loses to everything.
def scan_pick(better):
    def combine(a, b):
        a_nan, b_nan = a[0] != a[0], b[0] != b[0]
        wins = (a[1] < 0) | ((b[1] >= 0) & (b_nan | (~a_nan & better(b[0], a[0]))))
        return select(wins, b[0], a[0]), Int32(cutlass.select_(wins, Int32(b[1]), Int32(a[1])))

    return combine


cummax_combine = scan_pick(lambda b, a: b >= a)
cummin_combine = scan_pick(lambda b, a: b <= a)

SCAN_OPS = [
    ScanOp("cumsum", (Float32,), lambda: (Float32(0.0),), lambda s, xs, i: (s[0] + xs[0],),
           lambda a, b: (a[0] + b[0],), first, lambda x, dim: torch.cumsum(x, dim)),
    ScanOp("cumprod", (Float32,), lambda: (Float32(1.0),), lambda s, xs, i: (s[0] * xs[0],),
           lambda a, b: (a[0] * b[0],), first, lambda x, dim: torch.cumprod(x, dim)),
    ScanOp("cummax", (Float32, Int32), lambda: (Float32(-INF), Int32(-1)),
           lambda s, xs, i: cummax_combine(s, (xs[0], Int32(i))), cummax_combine, lambda s: s,
           lambda x, dim: tuple(torch.cummax(x, dim))),
    ScanOp("cummin", (Float32, Int32), lambda: (Float32(INF), Int32(-1)),
           lambda s, xs, i: cummin_combine(s, (xs[0], Int32(i))), cummin_combine, lambda s: s,
           lambda x, dim: tuple(torch.cummin(x, dim))),
    ScanOp("logcumsumexp", (Float32, Float32), lambda: (Float32(-INF), Float32(0.0)), lse_update, lse_combine,
           lambda s: (s[0] + cutlass.cute.math.log(s[1]),), lambda x, dim: torch.logcumsumexp(x, dim)),
]

# the count of set mask elements before each, and each selected element stored at that count
MASKED_SELECT = ScanOp("masked_select", (Int32,), lambda: (Int32(0),),
                       lambda s, xs, i: (s[0] + Int32(cutlass.select_(xs[1] != 0.0, Int32(1), Int32(0))),),
                       lambda a, b: (a[0] + b[0],), first, lambda x, mask: torch.masked_select(x, mask),
                       compact=True)
