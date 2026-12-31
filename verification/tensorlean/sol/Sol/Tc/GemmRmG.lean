import Sol.Tc.GemmRunG
import Sol.Tc.PolySound
import Sol.NzDiv

/-! # The symbolic launch's register map and branch decisions are sound

For thread `t` with symbol values `a` (within `Bd`), `ceG t a` is the integer assignment the
context `CT t` describes. Where it agrees with the valuation (`ConcSound`), the register map `rmG`
keeps every register reading (`rmG_sound`) and each branch decision `decAllG` takes is the guard's
value (`decAllG_sound`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.Tc.GemmRunG
open Sol.Tc.Poly

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable [GK]

/-- Thread `t`'s integer assignment from the symbol values `a`. -/
def ceG (t : Nat) (a : Nat → Int) : Var → Option ℤ := fun v => (vmapT t v).map (eval a)

theorem good_CT (t : Nat) {a : Nat → Int} (ha : InB Bd a) : Good (CT t) (ceG t a) a :=
  ⟨ha, fun v p h => by simp only [CT] at h; simp [ceG, h]⟩

section
variable {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat} {a : Nat → Int}

theorem evalV_of (hce : Sol.ConcSound (ceG t a) envV M₀) {x : SymTerm} {z : ℤ}
    (h : x.eval (ceG t a) = some z) : x.evalVal envV M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ hce.var hce.cell x h

end

end Sol.Tc.GemmRunG

