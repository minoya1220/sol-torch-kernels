import Sol.Tc.WarpTc

/-! # The lanes of an aligned tensor-core collective

`group_aligned`: when a lane waits at an aligned warp collective other than a barrier (`ldmatrix`,
`mma.sync`) and its warp lies wholly in the CTA, the group the CTA step performs is the whole warp,
in lane order, each lane waiting at the same instance. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem mapM_some_forall₂ {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ws : List β), l.mapM f = some ws → List.Forall₂ (fun a b => f a = some b) l ws
  | [], ws, h => by simp at h; subst h; exact .nil
  | a :: l, ws, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      rw [ha] at h
      dsimp only at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        exact .cons ha (mapM_some_forall₂ f l bs hl)

theorem forall₂_map_eq {α β : Type} {R : α → β → Prop} (g : α → β) (hg : ∀ a b, R a b → b = g a) :
    ∀ {l : List α} {ws : List β}, List.Forall₂ R l ws → ws = l.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [List.map_cons, ← hg _ _ h, forall₂_map_eq g hg hs]

/-- Lane `t`'s waiting state, or `w₀` where it waits at nothing. -/
def waitOf {n : Nat} (s : SCTAConfig 𝕜 n) (w₀ : Waiting 𝕜) (t : Nat) : Waiting 𝕜 :=
  match s.laneState t with
  | .waiting w => w
  | _ => w₀

theorem laneState_ne_absent' {n : Nat} {s : SCTAConfig 𝕜 n} {t : Nat} (ht : t < n) :
    s.laneState t ≠ .absent := by
  unfold SCTAConfig.laneState
  rw [dif_pos ht]
  dsimp only
  split
  · simp
  · split
    · split <;> simp
    · simp

/-- An `ldmatrix` or an `mma.sync`. -/
def isLdmMma : Instr → Bool
  | .ldmatrix .. | .mmaSync .. => true
  | _ => false

theorem isLdmMma_cases {i : Instr} (h : isLdmMma i = true) :
    (∃ tr ds a, i = .ldmatrix tr ds a) ∨ (∃ sp ty d a b c f, i = .mmaSync sp ty d a b c f) := by
  cases i <;> simp [isLdmMma] at h ⊢

set_option maxHeartbeats 2000000 in
theorem group_aligned {n : Nat} {s : SCTAConfig 𝕜 n} {t₀ : Nat} {w₀ : Waiting 𝕜}
    {ws : List (Nat × Waiting 𝕜)}
    (hn : t₀ / 32 * 32 + 32 ≤ n)
    (hl0 : s.laneState t₀ = .waiting w₀) (hal : isLdmMma w₀.instr = true)
    (hgrp : group s.laneState t₀ = .ok (some ws)) :
    ws = (List.range 32).map (fun l => (t₀ / 32 * 32 + l, waitOf s w₀ (t₀ / 32 * 32 + l))) ∧
      ∀ l < 32, s.laneState (t₀ / 32 * 32 + l) = .waiting (waitOf s w₀ (t₀ / 32 * 32 + l)) ∧
        (waitOf s w₀ (t₀ / 32 * 32 + l)).inst = w₀.inst := by
  set base := t₀ / 32 * 32 with hbase
  have hfil : ((List.range 32).map (base + ·)).filter (fun t => !(s.laneState t matches .absent)) =
      (List.range 32).map (base + ·) := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    have hne := laneState_ne_absent' (s := s) (t := base + l) (by have := List.mem_range.mp hl; omega)
    cases h : s.laneState (base + l) <;> simp_all
  -- the group's lanes, from its last step
  have key : ∀ (lanes : List Nat), lanes = (List.range 32).map (base + ·) →
      ∀ x : Except String (Option (List (Nat × Waiting 𝕜))),
      (x = .ok (lanes.mapM fun t => match s.laneState t with
        | .waiting w => if w.inst = w₀.inst then some (t, w) else none
        | _ => none)) → x = .ok (some ws) →
      ws = (List.range 32).map (fun l => (base + l, waitOf s w₀ (base + l))) ∧
        ∀ l < 32, s.laneState (base + l) = .waiting (waitOf s w₀ (base + l)) ∧
          (waitOf s w₀ (base + l)).inst = w₀.inst := by
    intro lanes hlanes x hx hxw
    rw [hx] at hxw
    simp only [Except.ok.injEq] at hxw
    have h2 := mapM_some_forall₂ _ _ _ hxw
    let f : Nat → Option (Nat × Waiting 𝕜) := fun t => match s.laneState t with
      | .waiting w => if w.inst = w₀.inst then some (t, w) else none
      | _ => none
    have hf : ∀ t p, f t = some p → p = (t, waitOf s w₀ t) ∧ s.laneState t = .waiting (waitOf s w₀ t) ∧
        (waitOf s w₀ t).inst = w₀.inst := by
      intro t p hp
      simp only [f] at hp
      split at hp
      · rename_i w hw
        split at hp
        · rename_i hi
          cases hp
          refine ⟨?_, ?_, ?_⟩ <;> simp_all [waitOf]
        · cases hp
      · cases hp
    have hws := forall₂_map_eq (R := fun a b => f a = some b) (fun t => (t, waitOf s w₀ t))
      (fun t p hp => (hf t p hp).1) h2
    refine ⟨by rw [hws, hlanes, List.map_map]; rfl, fun l hl => ?_⟩
    have hmem : base + l ∈ lanes := hlanes ▸ List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp h2
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
    have := hget i hi (by rw [← hlen]; exact hi)
    simp only [List.get_eq_getElem, hie] at this
    exact (hf _ _ this).2
  unfold group at hgrp
  rw [hl0] at hgrp
  dsimp only at hgrp
  rw [← hbase] at hgrp
  rw [(List.filter_eq_self (l := (List.range 32).map (fun x => base + x))).mpr (fun t ht => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    have hne := laneState_ne_absent' (s := s) (t := base + l) (by have := List.mem_range.mp hl; omega)
    cases h : s.laneState (base + l) <;> simp_all)] at hgrp
  rcases isLdmMma_cases hal with ⟨tr, ds, a, hw⟩ | ⟨sp, ty, d, a, b, c, f, hw⟩ <;>
  · rw [hw] at hgrp
    simp only [Instr.collective?] at hgrp
    split at hgrp
    · rename_i h; exact absurd h Bool.false_ne_true
    · simp only [bind, Except.bind, pure, Except.pure] at hgrp
      split at hgrp
      · simp [throw, throwThe, MonadExceptOf.throw, Except.tryCatch] at hgrp
      · split_ifs at hgrp with hd
        · exfalso
          simp only [hd, ↓reduceIte] at hgrp
          simp [throw, throwThe, MonadExceptOf.throw] at hgrp
        · simp only [Bool.not_eq_true] at hd
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hgrp
          exact key _ rfl _ rfl hgrp

end Sol.Tc.SymTc
