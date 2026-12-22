# Worst-case float error bounds for the reduction and softmax kernels

Lean 4 proofs (Mathlib, Lean 4.34.1) of worst-case error bounds for the algorithms that
`src/sol_kernels/reduction.py` runs: the blocked row sum and mean, Welford's variance with
Chan's merge, and the online softmax with its rescaling merges. The proofs are about models of
the algorithms in exact real arithmetic with a rounding model per operation, not about the PTX.
`gpu/measure.py` checks the bounds against the kernels' measured error on a card.

Every theorem below depends only on Lean's standard axioms (`ErrBounds/Axioms.lean` prints them).

## What is modelled

`ErrBounds/Kernel.lean` writes down the order in which `inner_kernel` (and `merge_kernel` for a
split row) combines one row: lane `L` of block `b` folds window positions
`((t S + b) tx + L) vec + i` into state `i`, then `merge_vec` (`mv`), the butterfly over lanes
and warps (`bal`, with `bal_split` showing the warp step gives the same tree), then the split
merge in block order. `plan_sum` proves the plan folds every row element exactly once, and
`rowPlan_height` bounds the longest path by `H = T + log2 vec + log2 tx` (plus `S` for `S`
splits), where `T = ceil(ceil((n + shift) / vec) / (S tx))`.

The model covers the inner mode with one reduced dim (rows reduced along their contiguous last
dim, aligned or not). The outer mode and several merged reduced dims are not modelled.

## Assumptions

* Every add and sub rounds to nearest float32 with relative error `u = 2^-24`, and nothing
  overflows. Multiplies, divides and the reciprocal are correctly rounded with relative error
  `u` plus an absolute `2^-150` for underflow. `s * e + c` may be fused or not (`MaModel`, with
  `ma_of_mul_add`). The PTX (`results`, from the card run) shows `sub/add/mul/fma.rn.f32`,
  `div.rn.f32` and `rcp.rn.f32` at these sites.
* Counts are exact (rows under `2^24` elements).
* Inputs are finite (no ±inf or NaN rows; the `special` and `posinf` cases are left out).
* exp: the kernels compute `exp(a - b)` as a rounded subtraction and the libdevice `expf`
  sequence ending in `ex2.approx.ftz`. `RealExp.E_of_core_small` and `E_of_core` derive the
  softmax proofs' exp model from the subtraction's rounding and one per-call bound on `expf`,
  `|expf(y) - exp(y)| ≤ εc exp(y) + ηc`. That bound is not proved: `measure.py` checks it on every
  float32 `y` in `[-8192, 0]` on the card. Measured: `εc = 2.36u` for `|y| ≤ 1`, `2.56u` over the
  whole range, `ηc = 2^-126` (results flushed to zero).

## The bounds

`A = ∑ |x|`. For a 16-bit output, `round_out` adds the final conversion (`u_o = 2^-8` bf16,
`2^-11` fp16).

| kernel | theorem | bound |
| --- | --- | --- |
| sum | `rowsum_err` | `|ŝ - ∑x| ≤ ((1+u)^H - 1) A` |
| mean | `rowmean_err` | `|m̂ - ∑x/n| ≤ ((1+u)^(H+2) - 1) A/n + 2^-150` |
| softmax state | `softmax_state` | max exact, `|ŝ - L| ≤ (ρ^H - 1) L`, `L = ∑ exp(x - max)`, `ρ = (1+u)^2 (1 + εE + n ηE + 2^-150)` |
| softmax output | `softmax_out` | `|ŷ - y| ≤ ((1+u)^2 (1+εE)/(1-θ) - 1) y + (1+u)^2 ηE/(1-θ) + 2^-150`, `θ = ρ^H - 1` |
| var | `row_welford`, `var_err` | mean within `α`, `M` within `β` of `∑x² - (∑x)²/n`, `(n, α, β) = wbnd P`; `|v̂ - M/q| ≤ (β + u(M+β))/q + 2^-150` |

`εE = (1+εc) e^(uR) - 1` and `ηE = ηc` for a row of range `R ≤ 110`; above, the cap form of
`E_of_core`. `wbnd` is an explicit recursion over the plan that depends on the counts and on the
row's range `D` and magnitude `X` only; `measure.py` mirrors it for each launch. In closed form
it grows like `α ≈ (levels) u (X + 2D)` and `β ≈ c u n D (D + X)` for the kernel's shallow trees.

## Measured against the bounds (RTX 5060 Ti, dev and held-out seed 4 cases)

`ratio` is the largest measured error over the bound in a case, maximum over the cases
(`results/summary-da82fdf.txt` has every group). Every case is inside its bound.

| kernel | fp32 ratio (dev / held-out) | bf16, fp16 ratio | note |
| --- | --- | --- | --- |
| sum | 0.34 / 0.34 | up to 0.996 | fp32: 0.34 at 3 elements, 0.0004 at 131072 |
| mean | 0.34 / 0.39 | up to 0.996 | as sum |
| var | 0.050 / 0.042 | up to 0.98 | median fp32 ratio 0.0002 |
| softmax_fwd | 0.15 / 0.15 | up to 0.998 | fp32: 0.15 at 7 elements, 0.0067 at 131072 |

For 16-bit outputs the conversion's half-ulp dominates, so the ratio sits near 1 by design. For
fp32 the bounds are within a factor of 3 to 7 for short rows and grow loose with row length:
the worst case adds `H` roundings at full size on every element, while the measured error of a
long fp32 sum stays near `0.02 u ∑|x|`. The variance bound is the loosest relative to its value: on fp32
rows of 64 normal values it is 5,600u of the variance, and its worst fp32 case is 0.24 of the
variance (3.95e6 u). Its `β` grows with `X`, so rows whose mean is large against their spread
get the loosest bound.

## Build

```
lake build ErrBounds.Final ErrBounds.RealExp ErrBounds.WelfordPlan
lake env lean ErrBounds/Axioms.lean
```

Mathlib builds from source if its cache is unreachable (about 20 minutes on 4 cores for the
modules imported here). On a card: `uv run python verification/errbounds/gpu/measure.py`
(about 2 minutes after setup).

## Not done

* The tie to TensorLean's kernel proofs (`rowsum_f32_tree` and the other `*Tree` theorems in
  `verification/tensorlean`): those prove the PTX computes a specific tree of float operations for
  fixed launches; that tree should be `rowPlan` for the same launch, which would make these bounds
  bounds on the PTX. The two packages build against different Lean dependencies, so this is a
  separate step.
* std (a square root on top of var), norm2, logsumexp, layer_norm and rms_norm finishes; the
  outer mode; bounds with ±inf in the row.
