import Sol.TcAny.Rename
import Sol.Tc.PolyEval

/-! # Renaming and the polynomial evaluator

The evaluator the decisions and the register rewrite use gives the same polynomial on a renamed term,
when the context maps each variable and its image alike. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm

variable {ρ : Var → Var}

theorem pev_rn {C : Sol.Tc.Poly.Ctx} (hC : ∀ v, C.vmap (ρ v) = C.vmap v) (x : SymTerm) :
    Sol.Tc.Poly.pev C (rn ρ x) = Sol.Tc.Poly.pev C x := by
  induction x with
  | const z => rfl
  | unknown => rfl
  | var v => simp [Sol.Tc.Poly.pev, hC]
  | app1 f a ih => simp only [rn_app1, Sol.Tc.Poly.pev, ih]
  | app2 f a b iha ihb => simp only [rn_app2, Sol.Tc.Poly.pev, iha, ihb]
  | app3 f a b c iha ihb ihc => cases f <;> simp only [rn_app3, Sol.Tc.Poly.pev, iha, ihb, ihc]

end Sol.TcAny
