import Sol.Fill

/-!
# The variance kernel's Welford steps as templates

Each template is one value of a three-value state (count `n`, mean `m`, sum of squared deviations
`M2`), written with holes: `h 0`, `h 1`, `h 2` for the own state and `h 3`, `h 4`, `h 5` for the
partner's (or `h 3` for the element, in `updT`). The forms are the kernel's, operand order
included, as `Sol.VarTree` checks against its terms.
-/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.VarTpl

def fo : FMods := { rnd := none, ftz := false, sat := false, approx := false, full := false }
def h (i : Nat) : SymTerm := .var (.bound i)
def fadd' (a b : SymTerm) : SymTerm := .app2 (.fbin .add fo .f32) a b
def fsub (a b : SymTerm) : SymTerm := .app2 (.fbin .sub fo .f32) a b
def fmul (a b : SymTerm) : SymTerm := .app2 (.fbin .mul fo .f32) a b
def fdiv (a b : SymTerm) : SymTerm := .app2 (.fbin .div fo .f32) a b
def feq (a b : SymTerm) : SymTerm := .app2 (.fsetp .eq false .f32 false) a b
def fle (a b : SymTerm) : SymTerm := .app2 (.fsetp .le false .f32 false) a b
def sel (c a b : SymTerm) : SymTerm := .app3 .selp c a b
def fma3 (a b c : SymTerm) : SymTerm := .app3 (.ffma fo .f32) a b c

/-- 1.0 as fp32 bits. -/
def one : SymTerm := .const 1065353216

/-- One element `x = h 3` into the state: `n' = n + 1`, `d = x - m`, `m' = m + d / n'`,
`M2' = fma (d, x - m', M2)`. -/
def updT : Nat → SymTerm
  | 0 => fadd' (h 0) one
  | 1 => fadd' (h 1) (fdiv (fsub (h 3) (h 1)) (fadd' (h 0) one))
  | _ => fma3 (fsub (h 3) (h 1)) (fsub (h 3) (fadd' (h 1) (fdiv (fsub (h 3) (h 1)) (fadd' (h 0) one)))) (h 2)

/-- The partner's share of the merged count: 0 if the count is 0, else `n_b / (n_a + n_b)`. -/
def wB (nab : SymTerm) : SymTerm := sel (feq nab (.const 0)) (.const 0) (fdiv (h 3) nab)

/-- Merging two accumulators of a lane (the first merge level). -/
def mrg1 : Nat → SymTerm
  | 0 => fadd' (h 3) (h 0)
  | 1 => fma3 (fsub (h 4) (h 1)) (wB (fadd' (h 3) (h 0))) (h 1)
  | _ => fma3 (fmul (fmul (fsub (h 4) (h 1)) (fsub (h 4) (h 1))) (h 0)) (wB (fadd' (h 3) (h 0))) (fadd' (h 5) (h 2))

/-- The second merge level, and the first butterfly. -/
def mrg2 : Nat → SymTerm
  | 0 => fadd' (h 3) (h 0)
  | 1 => fma3 (wB (fadd' (h 3) (h 0))) (fsub (h 4) (h 1)) (h 1)
  | _ => fma3 (wB (fadd' (h 3) (h 0))) (fmul (h 0) (fmul (fsub (h 4) (h 1)) (fsub (h 4) (h 1)))) (fadd' (h 5) (h 2))

/-- The other butterflies before the barrier. -/
def bfly : Nat → SymTerm
  | 0 => fadd' (h 0) (h 3)
  | 1 => fma3 (wB (fadd' (h 0) (h 3))) (fsub (h 4) (h 1)) (h 1)
  | _ => fma3 (wB (fadd' (h 0) (h 3))) (fmul (h 0) (fmul (fsub (h 4) (h 1)) (fsub (h 4) (h 1)))) (fadd' (h 5) (h 2))

/-- The first butterfly after the barrier. -/
def post : Nat → SymTerm
  | 0 => fadd' (h 0) (h 3)
  | 1 => fma3 (fsub (h 4) (h 1)) (wB (fadd' (h 0) (h 3))) (h 1)
  | _ => fma3 (wB (fadd' (h 0) (h 3))) (fmul (h 0) (fmul (fsub (h 4) (h 1)) (fsub (h 4) (h 1)))) (fadd' (h 2) (h 5))

/-- The last butterfly and the variance: `M2 / max (n - 1, 0)` (correction 1.0), the maximum as the
kernel's `setp.le` and `selp`. -/
def outT : SymTerm :=
  fdiv (fma3 (wB (fadd' (h 0) (h 3))) (fmul (h 0) (fmul (fsub (h 4) (h 1)) (fsub (h 4) (h 1)))) (fadd' (h 5) (h 2)))
    (sel (fle (fsub (fadd' (h 0) (h 3)) one) (.const 0)) (.const 0) (fsub (fadd' (h 0) (h 3)) one))

end Sol.VarTpl
