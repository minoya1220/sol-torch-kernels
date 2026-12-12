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

from sol_kernels.cute_utils import bits_of, float_of
from sol_kernels.reduction_ops import fmax, fmin, lse_combine, lse_update, select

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
    # The same scan without its error terms, used when no output is float32: a 16-bit output
    # rounds away far more than a float32 state loses, and the error terms cost cumprod and
    # logcumsumexp about a third of their speed.
    narrow: "ScanOp | None" = None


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

# cumprod carries its product as (m + c) * 2^e, with m in [0.5, 1), e an Int32 and c the rounding
# error of the products of mantissas so far, so that no product of a stretch of the line
# underflows or overflows where the running product does not: in a scan, a stretch's product can
# be tiny while the product before it is large, and a float32 product of the stretch would round
# as a subnormal, or turn 0 and then NaN against an inf before it. Moving the exponent out is
# exact, and each product's rounding error, from an fma, goes into c, so that a long line keeps
# about half an ulp where a plain float32 product loses one rounding per factor. 0, inf and NaN
# keep their own value as m, with c 0.
def pick_int(cond, a, b):
    return Int32(cutlass.select_(cond, Int32(a), Int32(b)))


def normalized(m, e):
    sub = (bits_of(m) & 0x7F800000) == 0  # 0 or subnormal: scale a subnormal into the normal range
    m2 = select(sub, m * 16777216.0, m)
    b = bits_of(m2)
    ex = (b >> 23) & 0xFF
    keep = (m == 0.0) | (ex == 0xFF)
    mantissa = float_of((b & -2139095041) | 0x3F000000)  # the sign and fraction bits of m, exponent -1
    return select(keep, m, mantissa), pick_int(keep, e, e - pick_int(sub, 24, 0) + ex - 126)


def prod_element(xs):
    m, e = normalized(xs[0], Int32(0))
    return m, Float32(0.0), e


def prod_combine(a, b):
    """Both mantissas are in [0.5, 1), or 1 (the identity), or 0, inf or NaN, so their product
    is in [0.25, 1) or one of those, and one doubling brings it back to [0.5, 1)."""
    p = a[0] * b[0]
    c = cutlass.cute.math.fma(a[0], b[0], -p) + (a[0] * b[1] + a[1] * b[0])
    special = (p == 0.0) | ((bits_of(p) & 0x7F800000) == 0x7F800000)
    small = ~special & (cutlass.cute.math.abs(p) < 0.5)
    return (select(small, p * 2.0, p), select(special, Float32(0.0), select(small, c * 2.0, c)),
            a[2] + b[2] - pick_int(small, 1, 0))


def pow2(k):  # 2^k for -126 <= k <= 127, exactly
    return float_of((k + 127) << 23)


def two_sum(a, b):
    """a + b and its rounding error, exactly."""
    s = a + b
    b_part = s - a
    return s, (a - (s - b_part)) + (b - b_part)


# cumsum carries its sum as (s, c): c holds the rounding error of every add so far (TwoSum), and
# the stored value is s + c. A scan's prefix passes through many adds at the full size of the
# running sum (lanes, warps, tiles, chunks), and a plain float32 sum lost up to 4.8 ulps of it on
# long rows of positive values; compensated, every element is within about half an ulp. Where s
# is inf or NaN, c is meaningless and s is stored.
def sum_combine(a, b):
    s, err = two_sum(a[0], b[0])
    return s, a[1] + b[1] + err


def sum_finish(s):
    finite = (bits_of(s[0]) & 0x7F800000) != 0x7F800000
    return (select(finite, s[0] + s[1], s[0]),)


def scaled(m, e):
    """m * 2^e in three steps of the same sign, so that only the last can round."""
    e = cutlass.max(cutlass.min(e, Int32(300)), Int32(-300))
    a = e // 3
    b = (e - a) // 2
    return m * pow2(a) * pow2(b) * pow2(e - a - b)


def prod_finish(s):
    return (scaled(s[0] + s[1], s[2]),)


def narrow_prod_combine(a, b):
    return normalized(a[0] * b[0], a[1] + b[1])


# logcumsumexp carries (m, s, c): the largest element so far, the sum s of exp(x - m) over the
# elements so far and the rounding error c of that sum, as cumsum does, and stores m + log(s + c).
# Without c, a line walked by one thread (the outer mode) adds thousands of terms near 1 to s one
# after another, and on long columns of values near 1 lost 25 float32 ulps of the result. Moving
# s to a new m multiplies it by exp(old m - m), whose rounding error an fma gives.
def rescaled(s, c, e):
    p = s * e
    return p, c * e + cutlass.cute.math.fma(s, e, -p)


def lse_c_update(st, xs, i):
    x = xs[0]
    m = fmax(st[0], x)
    small = fmin(st[0], x)
    e = select(small == m, 1.0, cutlass.cute.math.exp(small - m))  # also when both are -inf or inf
    grow = x > st[0]
    moved_s, moved_c = rescaled(st[1], st[2], e)
    s, err = two_sum(select(grow, moved_s, st[1]), select(grow, Float32(1.0), e))
    return m, s, select(grow, moved_c, st[2]) + err


def lse_c_combine(a, b):
    m = fmax(a[0], b[0])
    sa, ca = rescaled(a[1], a[2], select(a[0] == m, 1.0, cutlass.cute.math.exp(a[0] - m)))
    sb, cb = rescaled(b[1], b[2], select(b[0] == m, 1.0, cutlass.cute.math.exp(b[0] - m)))
    s, err = two_sum(sa, sb)
    return m, s, ca + cb + err


SCAN_OPS = [
    ScanOp("cumsum", (Float32, Float32), lambda: (Float32(0.0), Float32(0.0)),
           lambda s, xs, i: sum_combine(s, (xs[0], Float32(0.0))), sum_combine, sum_finish,
           lambda x, dim: torch.cumsum(x, dim)),
    ScanOp("cumprod", (Float32, Float32, Int32), lambda: (Float32(1.0), Float32(0.0), Int32(0)),
           lambda s, xs, i: prod_combine(s, prod_element(xs)), prod_combine, prod_finish,
           lambda x, dim: torch.cumprod(x, dim),
           narrow=ScanOp("cumprod", (Float32, Int32), lambda: (Float32(1.0), Int32(0)),
                         lambda s, xs, i: narrow_prod_combine(s, normalized(xs[0], Int32(0))), narrow_prod_combine,
                         lambda s: (scaled(s[0], s[1]),), lambda x, dim: torch.cumprod(x, dim))),
    ScanOp("cummax", (Float32, Int32), lambda: (Float32(-INF), Int32(-1)),
           lambda s, xs, i: cummax_combine(s, (xs[0], Int32(i))), cummax_combine, lambda s: s,
           lambda x, dim: tuple(torch.cummax(x, dim))),
    ScanOp("cummin", (Float32, Int32), lambda: (Float32(INF), Int32(-1)),
           lambda s, xs, i: cummin_combine(s, (xs[0], Int32(i))), cummin_combine, lambda s: s,
           lambda x, dim: tuple(torch.cummin(x, dim))),
    ScanOp("logcumsumexp", (Float32, Float32, Float32), lambda: (Float32(-INF), Float32(0.0), Float32(0.0)),
           lse_c_update, lse_c_combine, lambda s: (s[0] + cutlass.cute.math.log(s[1] + s[2]),),
           lambda x, dim: torch.logcumsumexp(x, dim),
           narrow=ScanOp("logcumsumexp", (Float32, Float32), lambda: (Float32(-INF), Float32(0.0)), lse_update,
                         lse_combine, lambda s: (s[0] + cutlass.cute.math.log(s[1]),),
                         lambda x, dim: torch.logcumsumexp(x, dim))),
]

# the count of set mask elements before each, and each selected element stored at that count
MASKED_SELECT = ScanOp("masked_select", (Int32,), lambda: (Int32(0),),
                       lambda s, xs, i: (s[0] + Int32(cutlass.select_(xs[1] != 0.0, Int32(1), Int32(0))),),
                       lambda a, b: (a[0] + b[0],), first, lambda x, mask: torch.masked_select(x, mask),
                       compact=True)
