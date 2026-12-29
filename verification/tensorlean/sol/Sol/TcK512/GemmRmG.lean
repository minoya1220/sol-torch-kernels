import Sol.TcK512.GemmRunG
import Sol.Tc.PolySound
import Sol.NzDiv

/-! # The symbolic launch's register map and branch decisions are sound

For thread `t` with symbol values `a` (within `Bd`), `ceG t a` is the integer assignment the
context `CT t` describes. Where it agrees with the valuation (`ConcSound`), the register map `rmG`
keeps every register reading (`rmG_sound`) and each branch decision `decAllG` takes is the guard's
value (`decAllG_sound`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.TcK512.GemmRunG
open Sol.Tc
open Sol.Tc.Poly

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Thread `t`'s integer assignment from the symbol values `a`. -/
def ceG (t : Nat) (a : Nat → Int) : Var → Option ℤ := fun v => (vmapT t v).map (eval a)

theorem good_CT (t : Nat) {a : Nat → Int} (ha : InB Bd a) : Good (CT t) (ceG t a) a :=
  ⟨ha, fun v p h => by simp only [CT] at h; simp [ceG, h]⟩

theorem vmap0_sub (t : Nat) (v : Var) (p : Poly) (h : vmap0 v = some p) : vmapT t v = some p := by
  cases v <;> first | (simp [vmap0] at h; done) | exact h

theorem good_C0 (t : Nat) {a : Nat → Int} (ha : InB Bd a) : Good C0 (ceG t a) a :=
  (good_CT t ha).weaken rfl (fun v p h => vmap0_sub t v p h)

theorem mem_lanes' {i : Nat} (hi : i < 128) : i ∈ Sol.TcK512.GemmRun.lanes := List.mem_range.mpr hi

section
variable {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat} {a : Nat → Int}

theorem evalV_of (hce : Sol.ConcSound (ceG t a) envV M₀) {x : SymTerm} {z : ℤ}
    (h : x.eval (ceG t a) = some z) : x.evalVal envV M₀ = some (.int z) :=
  SymTerm.evalVal_of_eval M₀ hce.var hce.cell x h

theorem rebuild_sound (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) {τ : Ty} {x : SymTerm}
    {v : τ.Holds 𝕜} {p : Poly} (hev : x.eval (ceG t a) = some (eval a p)) (hr : ReadsVal envV M₀ τ x v) :
    ReadsVal envV M₀ τ (rebuild x p) v := by
  unfold rebuild
  split
  · rename_i c hc
    rw [eval_of_asConst hc] at hev
    exact Sol.readsVal_const_of_eval hr (evalV_of hce hev)
  · dsimp only
    split
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hp, hm⟩ := hok
      have ht := pev_sound (good_C0 t ha) _ hp
      simp only [mk1Plain, Bool.and_eq_true, symTermEq_iff] at hm
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hm
      exact Sol.readsVal_of_eval_eq hr (evalV_of hce hev) (evalV_of hce ht) h1 h2 h3 h4 h5 h6 h7
    · exact hr

theorem rmG_sound (ht : t < 128) (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) :
    Sol.RegMapSound rmG envV M₀ := by
  intro τ x v hr
  unfold rmG uniP
  split
  · exact hr
  · split
    · rename_i p hp
      exact rebuild_sound ha hce (pev_sound (good_C0 t ha) _ hp) hr
    · split
      · rename_i p hp
        split
        · rename_i hall
          have hpt := List.all_eq_true.mp hall t (mem_lanes' ht)
          simp only [beq_iff_eq] at hpt
          exact rebuild_sound ha hce (pev_sound (good_CT t ha) _ hpt) hr
        · exact hr
      · exact hr

theorem decOfG_sound (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) {g : SymTerm} {b : Bool}
    (h : decOfG t g = some b) : g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  unfold decOfG at h
  rcases hp : pev (CT t) g with _ | p <;> rw [hp] at h
  · cases h
  simp only [Option.bind_some] at h
  have he := pev_sound (good_CT t ha) _ hp
  rcases hc : asConst p with _ | c <;> rw [hc] at h
  · cases h
  rw [eval_of_asConst hc] at he
  by_cases h1 : c = 1
  · subst h1; simp only [Option.some.injEq] at h; subst h; simpa using evalV_of hce he
  · by_cases h0 : c = 0
    · subst h0; simp only [Option.some.injEq] at h; subst h; simpa using evalV_of hce he
    · split at h
      · rename_i heq; cases heq; exact absurd rfl h1
      · rename_i heq; cases heq; exact absurd rfl h0
      · cases h

theorem decAllG_sound (ht : t < 128) (ha : InB Bd a) (hce : Sol.ConcSound (ceG t a) envV M₀) :
    ∀ g b, decAllG g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decAllG at h
  rcases h0 : decOfG 0 g with _ | b0 <;> rw [h0] at h
  · cases h
  simp only at h
  split at h
  · rename_i hall
    cases h
    have hi := List.all_eq_true.mp hall t (mem_lanes' ht)
    simp only [beq_iff_eq] at hi
    exact decOfG_sound ha hce hi
  · cases h

end

end Sol.TcK512.GemmRunG
