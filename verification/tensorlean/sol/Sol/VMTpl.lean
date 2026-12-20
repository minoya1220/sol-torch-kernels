import Sol.VarTpl

/-!
# The variance-and-mean kernel's steps as templates

`Sol.VarTpl` for a four-value state: Welford's count `n`, mean `m` and sum of squared deviations
`M2`, and a plain sum `s` for the mean. Holes `h 0` to `h 3` are the own state and `h 4` to `h 7` the
partner's (or `h 4` for the element, in `updT`). The forms are the kernel's, operand order included,
as `Sol.VMTree` checks against its terms. The plain sum's operand order differs between the merge
levels and the butterflies, so the first butterfly has its own template (`bfly0`).
-/

open PtxSem.Semantics PtxSem.Symbolic Sol.VarTpl

namespace Sol.VMTpl

/-- The partner's share of the merged count: 0 if the count is 0, else `n_b / (n_a + n_b)`. -/
def wB (nab : SymTerm) : SymTerm := sel (feq nab (.const 0)) (.const 0) (fdiv (h 4) nab)

/-- One element `x = h 4` into the state: `n' = n + 1`, `d = x - m`, `m' = m + d / n'`,
`M2' = fma (d, x - m', M2)`, `s' = s + x`. -/
def updT : Nat → SymTerm
  | 0 => fadd' (h 0) one
  | 1 => fadd' (h 1) (fdiv (fsub (h 4) (h 1)) (fadd' (h 0) one))
  | 2 => fma3 (fsub (h 4) (h 1)) (fsub (h 4) (fadd' (h 1) (fdiv (fsub (h 4) (h 1)) (fadd' (h 0) one)))) (h 2)
  | _ => fadd' (h 3) (h 4)

/-- Merging two accumulators of a lane (the first merge level). -/
def mrg1 : Nat → SymTerm
  | 0 => fadd' (h 4) (h 0)
  | 1 => fma3 (fsub (h 5) (h 1)) (wB (fadd' (h 4) (h 0))) (h 1)
  | 2 => fma3 (fmul (fmul (fsub (h 5) (h 1)) (fsub (h 5) (h 1))) (h 0)) (wB (fadd' (h 4) (h 0))) (fadd' (h 6) (h 2))
  | _ => fadd' (h 7) (h 3)

/-- The second merge level. -/
def mrg2 : Nat → SymTerm
  | 0 => fadd' (h 4) (h 0)
  | 1 => fma3 (wB (fadd' (h 4) (h 0))) (fsub (h 5) (h 1)) (h 1)
  | 2 => fma3 (wB (fadd' (h 4) (h 0))) (fmul (h 0) (fmul (fsub (h 5) (h 1)) (fsub (h 5) (h 1)))) (fadd' (h 6) (h 2))
  | _ => fadd' (h 7) (h 3)

/-- The first butterfly: `mrg2` with the plain sum's operands swapped. -/
def bfly0 : Nat → SymTerm
  | 0 => fadd' (h 4) (h 0)
  | 1 => fma3 (wB (fadd' (h 4) (h 0))) (fsub (h 5) (h 1)) (h 1)
  | 2 => fma3 (wB (fadd' (h 4) (h 0))) (fmul (h 0) (fmul (fsub (h 5) (h 1)) (fsub (h 5) (h 1)))) (fadd' (h 6) (h 2))
  | _ => fadd' (h 3) (h 7)

/-- The other butterflies before the barrier. -/
def bfly : Nat → SymTerm
  | 0 => fadd' (h 0) (h 4)
  | 1 => fma3 (wB (fadd' (h 0) (h 4))) (fsub (h 5) (h 1)) (h 1)
  | 2 => fma3 (wB (fadd' (h 0) (h 4))) (fmul (h 0) (fmul (fsub (h 5) (h 1)) (fsub (h 5) (h 1)))) (fadd' (h 6) (h 2))
  | _ => fadd' (h 3) (h 7)

/-- The first butterfly after the barrier. -/
def post : Nat → SymTerm
  | 0 => fadd' (h 0) (h 4)
  | 1 => fma3 (fsub (h 5) (h 1)) (wB (fadd' (h 0) (h 4))) (h 1)
  | 2 => fma3 (wB (fadd' (h 0) (h 4))) (fmul (h 0) (fmul (fsub (h 5) (h 1)) (fsub (h 5) (h 1)))) (fadd' (h 2) (h 6))
  | _ => fadd' (h 3) (h 7)

/-- The last butterfly and the variance: `M2 / max (n - 1, 0)` (correction 1.0), the maximum as the
kernel's `setp.le` and `selp`. The kernel skips this butterfly's mean. -/
def outT : SymTerm :=
  fdiv (fma3 (wB (fadd' (h 0) (h 4))) (fmul (h 0) (fmul (fsub (h 5) (h 1)) (fsub (h 5) (h 1)))) (fadd' (h 2) (h 6)))
    (sel (fle (fsub (fadd' (h 0) (h 4)) one) (.const 0)) (.const 0) (fsub (fadd' (h 0) (h 4)) one))

/-- `rcp.rn.f32` of 1024.0. -/
def rcpN : SymTerm := .app1 (.fun1 .rcp fo .f32) (.const 1149239296)

/-- The last butterfly's plain sum and the mean: `rcp (1024.0) * (s + s')`. -/
def outM : SymTerm := fmul rcpN (fadd' (h 3) (h 7))

end Sol.VMTpl
