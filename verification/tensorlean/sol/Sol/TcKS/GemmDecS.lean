import Sol.TcKS.GemmRmG

/-! # The tile-count branch decisions are sound

`decK T` reads each guard with symbol 9 fixed at `T - 3` (`sub9`). Where the symbol values have
`a 9 = T - 3`, that reading agrees with `ceG` (`good_CtK`), so `decK T` and `decS T` take each guard's
value (`decK_sound`, `decS_sound`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.TcKS.GemmRunG
open Sol.Tc.Poly

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem monoEval_sub9 (a : Nat → Int) (c : Int) (h : a 9 = c) :
    ∀ m : Mono, monoEval a (m.filter (· ≠ 9)) * c ^ (m.count 9) = monoEval a m
  | [] => by simp [monoEval]
  | i :: m => by
    have ih := monoEval_sub9 a c h m
    by_cases hi : i = 9
    · subst hi
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.count_cons_self, pow_succ]
      simp only [monoEval, List.foldr_cons] at ih ⊢
      rw [h, ← ih]; ring
    · have hc : List.count 9 (i :: m) = List.count 9 m := by
        simp [List.count_cons, Ne.symm hi, hi]
      rw [hc, List.filter_cons_of_pos (by simpa using hi)]
      simp only [monoEval, List.foldr_cons] at ih ⊢
      rw [← ih]; ring

theorem eval_sub9 (a : Nat → Int) (c : Int) (h : a 9 = c) (p : Poly) : eval a (sub9 c p) = eval a p := by
  unfold sub9
  rw [eval_norm]
  induction p with
  | nil => rfl
  | cons mc p ih =>
    simp only [List.map_cons, eval, List.foldr_cons] at ih ⊢
    rw [ih, ← monoEval_sub9 a c h mc.1]; ring

theorem good_CtK (T t : Nat) {a : Nat → Int} (ha : InB Bd a) (h9 : a 9 = (T : Int) - 3) :
    Good (CtK T t) (ceG t a) a := by
  refine ⟨ha, fun v p hv => ?_⟩
  simp only [CtK] at hv
  rcases hq : vmapT t v with _ | q <;> rw [hq] at hv
  · cases hv
  simp only [Option.map_some, Option.some.injEq] at hv
  subst hv
  simp [ceG, hq, eval_sub9 a _ h9]

section
variable {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : Nat} {a : Nat → Int}

theorem decOfK_sound {T : Nat} (ha : InB Bd a) (h9 : a 9 = (T : Int) - 3)
    (hce : Sol.ConcSound (ceG t a) envV M₀) {g : SymTerm} {b : Bool}
    (h : decOfK T t g = some b) : g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  unfold decOfK at h
  rcases hp : pev (CtK T t) g with _ | p <;> rw [hp] at h
  · cases h
  simp only [Option.bind_some] at h
  have he := pev_sound (good_CtK T t ha h9) _ hp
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

theorem decK_sound {T : Nat} (ht : t < 128) (ha : InB Bd a) (h9 : a 9 = (T : Int) - 3)
    (hce : Sol.ConcSound (ceG t a) envV M₀) :
    ∀ g b, decK T g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decK at h
  rcases h0 : decOfK T 0 g with _ | b0 <;> rw [h0] at h
  · cases h
  simp only at h
  split at h
  · rename_i hall
    cases h
    have hi := List.all_eq_true.mp hall t (mem_lanes' ht)
    simp only [beq_iff_eq] at hi
    exact decOfK_sound ha h9 hce hi
  · cases h

theorem decS_sound {T : Nat} (ht : t < 128) (ha : InB Bd a) (h9 : a 9 = (T : Int) - 3)
    (hce : Sol.ConcSound (ceG t a) envV M₀) :
    ∀ g b, decS T g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro g b h
  unfold decS at h
  rcases h0 : decAllG g with _ | b0
  · rw [h0] at h; exact decK_sound ht ha h9 hce g b h
  · rw [h0] at h; cases h; exact decAllG_sound ht ha hce g b h0

end

end Sol.TcKS.GemmRunG
