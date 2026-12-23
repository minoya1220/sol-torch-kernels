import Sol.WarpEnv

/-!
# Templates with holes

`fill args tpl` replaces each hole `.var (.bound i)` of the template `tpl` by `args i`. For a closed
template (`closedT`: no variable but holes, no function that reads the valuation), `fill_congr`:
filling with arguments of equal values gives equal values, under any two valuations. The tree
statements of the multi-value reductions use it: a combine is a template over the six values
(three own, three from the partner).
-/

open PtxSem.Semantics PtxSem.Symbolic Sol.WarpEnv

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

def fill (args : Nat → SymTerm) : SymTerm → SymTerm
  | .var (.bound i) => args i
  | .app1 f a => .app1 f (fill args a)
  | .app2 f a b => .app2 f (fill args a) (fill args b)
  | .app3 f a b c => .app3 f (fill args a) (fill args b) (fill args c)
  | t => t

def closedT : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.bound _) => true
  | .var _ => false
  | .app1 _ a => closedT a
  | .app2 f a b => fn2EnvFree f && closedT a && closedT b
  | .app3 f a b c => fn3EnvFree f && closedT a && closedT b && closedT c

theorem fill_congr {e₁ e₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜) {a₁ a₂ : Nat → SymTerm}
    (hargs : ∀ i, (a₁ i).evalVal e₁ M₀ = (a₂ i).evalVal e₂ M₀) :
    ∀ t : SymTerm, closedT t = true → (fill a₁ t).evalVal e₁ M₀ = (fill a₂ t).evalVal e₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by
    cases v <;> simp [closedT] at h
    exact hargs _
  | .app1 f a, h => by
    simp only [closedT] at h
    simp only [fill, SymTerm.evalVal, fill_congr M₀ hargs a h]
  | .app2 f a b, h => by
    simp only [closedT, Bool.and_eq_true] at h
    obtain ⟨⟨hf, ha⟩, hb⟩ := h
    simp only [fill, SymTerm.evalVal, fill_congr M₀ hargs a ha, fill_congr M₀ hargs b hb,
      fn2_evalVal_congr (e₁ := e₁) (e₂ := e₂) M₀ hf]
  | .app3 f a b c, h => by
    simp only [closedT, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    have iha := fill_congr M₀ hargs a ha
    have ihb := fill_congr M₀ hargs b hb
    have ihc := fill_congr M₀ hargs c hc
    cases f <;> simp [fn3EnvFree] at hf <;> simp only [fill, SymTerm.evalVal, iha, ihb, ihc]

/-- A term with no variable at all and no function that reads the valuation. -/
def closedT0 : SymTerm → Bool
  | .const _ | .unknown => true
  | .var _ => false
  | .app1 _ a => closedT0 a
  | .app2 f a b => fn2EnvFree f && closedT0 a && closedT0 b
  | .app3 f a b c => fn3EnvFree f && closedT0 a && closedT0 b && closedT0 c

/-- Such a term's value does not depend on the valuation. -/
theorem closed_env {e₁ e₂ : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜) :
    ∀ t : SymTerm, closedT0 t = true → t.evalVal e₁ M₀ = t.evalVal e₂ M₀
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var _, h => by simp [closedT0] at h
  | .app1 f a, h => by
    simp only [closedT0] at h
    simp only [SymTerm.evalVal, closed_env (e₁ := e₁) (e₂ := e₂) M₀ a h]
  | .app2 f a b, h => by
    simp only [closedT0, Bool.and_eq_true] at h
    obtain ⟨⟨hf, ha⟩, hb⟩ := h
    simp only [SymTerm.evalVal, closed_env (e₁ := e₁) (e₂ := e₂) M₀ a ha, closed_env (e₁ := e₁) (e₂ := e₂) M₀ b hb,
      fn2_evalVal_congr (e₁ := e₁) (e₂ := e₂) M₀ hf]
  | .app3 f a b c, h => by
    simp only [closedT0, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, ha⟩, hb⟩, hc⟩ := h
    have iha := closed_env (e₁ := e₁) (e₂ := e₂) M₀ a ha
    have ihb := closed_env (e₁ := e₁) (e₂ := e₂) M₀ b hb
    have ihc := closed_env (e₁ := e₁) (e₂ := e₂) M₀ c hc
    cases f <;> simp [fn3EnvFree] at hf <;> simp only [SymTerm.evalVal, iha, ihb, ihc]

/-- Filling a closed template with terms that have no variables gives a term with no variables. -/
theorem fill_closed {a : Nat → SymTerm} (ha : ∀ i, closedT0 (a i) = true) :
    ∀ t : SymTerm, closedT t = true → closedT0 (fill a t) = true
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by cases v <;> simp [closedT] at h; exact ha _
  | .app1 _ x, h => by simp only [closedT] at h; simp only [fill, closedT0, fill_closed ha x h]
  | .app2 f x y, h => by
    simp only [closedT, Bool.and_eq_true] at h
    simp only [fill, closedT0, h.1.1, fill_closed ha x h.1.2, fill_closed ha y h.2, Bool.and_self]
  | .app3 f x y z, h => by
    simp only [closedT, Bool.and_eq_true] at h
    simp only [fill, closedT0, h.1.1.1, fill_closed ha x h.1.1.2, fill_closed ha y h.1.2,
      fill_closed ha z h.2, Bool.and_self]

end Sol

#print axioms Sol.fill_congr
#print axioms Sol.closed_env
#print axioms Sol.fill_closed
