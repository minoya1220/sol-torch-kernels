import Sol.TcAny.K512
import Sol.Conc

/-! # The K = 512 three-trip relation

How the registers three trips on relate to those now: the loop's tensor-core values renamed by 768
places; the trip register and loop counter 3 on, the column offset 192 on, the global offset 384 on;
the eight copy addresses (a loop-invariant base plus the global offset) 384 on in their constant;
the accumulators any sums. Here: the relation and what the register rewrite does to it. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- An accumulator: a floating-point operation at the head. -/
def IsAcc : SymTerm → Bool
  | .app2 (.fbin ..) _ _ => true
  | _ => false

/-- The eight copy-address registers. -/
def addrKey (k : RegKey) : Bool := k.1 == 4 && 61 ≤ k.2 && k.2 ≤ 68

/-- The relation on one register. -/
def KeyRel (k : RegKey) (x y : SymTerm) : Prop :=
  if k = (3, 668) ∨ k = (3, 630) then ∃ z, x = .const z ∧ y = .const (z + 3)
  else if k = (3, 631) then ∃ z, x = .const z ∧ y = .const (z + 192)
  else if k = (4, 60) then ∃ z, x = .const z ∧ y = .const (z + 384)
  else if addrKey k then ∃ t X c, x = .app2 (.ibin .add t) X (.const c) ∧
    y = .app2 (.ibin .add t) (rn (ρL 768) X) (.const (c + 384))
  else if IsAcc x then IsAcc y = true
  else y = rn (ρL 768) x

/-- The relation on register files. -/
def TripRel (a b : PureRegs) : Prop :=
  a.base = b.base ∧ ∀ τ i, KeyRel (tyCode τ, i) (a.get τ i) (b.get τ i)

end Sol.TcAny
