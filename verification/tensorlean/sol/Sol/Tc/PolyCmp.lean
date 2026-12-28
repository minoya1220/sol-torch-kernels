import Sol.Tc.PolySound

/-! # A comparison of two polynomials

`setp` of two terms that `pev` reads as polynomials, each within `[0, 2^31)` over the box: its
value is the comparison of the two polynomials' values (`setp_eval`). A copy's row test and the
epilogue's store tests are such comparisons. -/

namespace Sol.Tc.Poly
open PtxSem.Semantics PtxSem.Symbolic

/-- The comparison's operands read as polynomials, each within `[0, 2^31)` over the box. -/
def cmpOK (C : Ctx) (X Y : SymTerm) : Option (Poly × Poly) := do
  let p ← pev C X
  let q ← pev C Y
  if decide (0 ≤ (ival C.B p).1) && decide ((ival C.B p).2 < 2 ^ 31) &&
      decide (0 ≤ (ival C.B q).1) && decide ((ival C.B q).2 < 2 ^ 31) then some (p, q) else none

theorem setp_eval {C : Ctx} {env : Var → Option ℤ} {a : Nat → Int} (hg : Good C env a)
    {c : Cmp} {t : ITy} (ht : t.width = .w32) {X Y : SymTerm} {p q : Poly}
    (h : cmpOK C X Y = some (p, q)) :
    (SymTerm.app2 (.setp c t) X Y).eval env = some (if c.eval (eval a p) (eval a q) then 1 else 0) := by
  simp only [cmpOK, Option.bind_eq_bind] at h
  rcases hp : pev C X with _ | p' <;> rw [hp] at h
  · cases h
  rcases hq : pev C Y with _ | q' <;> simp only [hq, Option.bind_some, Option.bind_none] at h
  · cases h

  split at h
  · rename_i hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
    have hb := hg.1
    have ip := ival_sound hb p'
    have iq := ival_sound hb q'
    rw [SymTerm.eval, pev_sound hg X hp, pev_sound hg Y hq]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.eval]
    have hs : ∀ z : ℤ, 0 ≤ z → z < 2 ^ 31 → toSigned t.width z = z := by
      intro z h0 h1; rw [ht]; simp [toSigned, Width.bits]; omega
    by_cases hbs : t.basic = .s
    · simp only [hbs, ite_true]
      rw [hs _ (by omega) (by omega), hs _ (by omega) (by omega)]
    · simp only [hbs, ite_false]
  · cases h

end Sol.Tc.Poly
