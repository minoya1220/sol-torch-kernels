import Sol.Tc.WarpLdm

/-! # What a performed warp `ldmatrix` names

The converse of `ldmatrix_x4_perform`: when the warp step succeeds, each lane's row address, its
cell, its alignment and its columns are as the semantics needs them. -/
namespace Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem mapM_ok_mem {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    cases hfa : f a with
    | error e => rw [hfa] at h; cases h
    | ok b =>
      rw [hfa] at h
      simp only at h
      cases hm : l.mapM f with
      | error e => rw [hm] at h; cases h
      | ok bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, hfa⟩
        · exact mapM_ok_mem f l bs hm x hx

/-- A warp's `ldmatrix.x4` that the collective performs: every row's address, cell, alignment and
columns are as the semantics needs them. -/
theorem ldm_row_ok (L : Launch 𝕜) (sh : CTAShared 𝕜) (base : Nat) (hb : base % 32 = 0)
    (w : Nat → Waiting 𝕜) (ds : List (Reg B32)) (a : Address B32)
    (hw : ∀ l, (w l).instr = .ldmatrix false ds a) (hlen : ds.length = 4) {r}
    (h : performCollective L ((List.range 32).map fun l => (base + l, w l)) sh = .ok r)
    (j c : Nat) (hj : j < 32) (hc : c < 8) :
    ∃ q0 p0 v, (w j).th.addr? a = some q0 ∧ L.sharedCell (base + j) false q0 = some p0 ∧ p0 % 16 = 0 ∧
      sh.mbarIn p0 16 = false ∧ sh.shared.load (p0 + 2 * c) .w16 = some v := by
  unfold performCollective at h
  simp only [List.head?_map, List.head?_range] at h
  rw [if_neg (by decide : ¬ (32:ℕ) = 0)] at h
  simp only [Option.map, Nat.add_zero] at h
  rw [hw 0] at h
  dsimp only at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i ths hm
  set l := 4 * (j % 8) + c / 2 with hl
  have hl32 : l < 32 := by omega
  obtain ⟨y, hy⟩ := mapM_ok_mem _ _ _ hm (base + l, w l) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl32, rfl⟩)
  simp only [hw l, hlen] at hy
  split at hy
  · cases hy
  rename_i vs hvs
  obtain ⟨v2, hv2⟩ := mapM_ok_mem _ _ _ hvs (j / 8) (List.mem_range.mpr (by omega))
  have hmod : (base + l) % 32 = l := by omega
  have hbb : base / 32 * 32 = base := by omega
  have hr1 : base + 8 * (j / 8) + l / 4 = base + j := by omega
  have hl4 : l % 4 = c / 2 := by omega
  simp only [hmod, hbb, hr1, hl4, Bool.false_eq_true, ↓reduceIte, find_range_map base w 32 j hj, hw j] at hv2
  cases hq : (w j).th.addr? a with
  | none => simp only [hq] at hv2; cases hv2
  | some q0 =>
    simp only [hq] at hv2
    cases hp : L.sharedCell (base + j) false q0 with
    | none => simp only [hp] at hv2; cases hv2
    | some p0 =>
      simp only [hp] at hv2
      by_cases hal : p0 % 16 = 0
      · by_cases hmb : sh.mbarIn p0 16 = true
        · simp [hal, hmb, throw, throwThe, MonadExceptOf.throw] at hv2
        · simp only [ne_eq, hal, not_true_eq_false, ↓reduceIte, hmb, Bool.false_eq_true, pure,
            Except.pure] at hv2
          rw [Bool.not_eq_true] at hmb
          cases hld0 : sh.shared.load (p0 + 2 * (2 * (c / 2))) .w16 with
          | none => simp [hld0, throw, throwThe, MonadExceptOf.throw] at hv2
          | some v0 =>
            simp only [hld0] at hv2
            cases hld1 : sh.shared.load (p0 + 2 * (2 * (c / 2) + 1)) .w16 with
            | none => simp [hld1, throw, throwThe, MonadExceptOf.throw] at hv2
            | some v1 =>
              rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
              · refine ⟨q0, p0, v0, rfl, hp, hal, hmb, ?_⟩
                rw [show 2 * (2 * (c / 2)) = 2 * c by omega] at hld0; exact hld0
              · refine ⟨q0, p0, v1, rfl, hp, hal, hmb, ?_⟩
                rw [show 2 * (2 * (c / 2) + 1) = 2 * c by omega] at hld1; exact hld1
      · simp [hal, throw, throwThe, MonadExceptOf.throw] at hv2

theorem execWarp_ldm_perform {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {base : Nat} {W : Nat → Waiting 𝕜}
    {ds : List (Reg B32)} {a : Address B32} (hWi : ∀ l, (W l).instr = .ldmatrix false ds a)
    {ths : List (Nat × Thread 𝕜)}
    (hexec : execWarp L ((List.range 32).map fun l => (base + l, W l)) sh = .ok (ths, sh')) :
    ∃ r, performCollective L ((List.range 32).map fun l => (base + l, W l)) sh = .ok r := by
  unfold execWarp at hexec
  simp only [List.head?_map, List.head?_range, if_neg (by decide : ¬ (32:ℕ) = 0), Option.map, Nat.add_zero] at hexec
  rw [hWi 0] at hexec
  dsimp only at hexec
  split_ifs at hexec
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hexec; done)
  cases hp : performCollective L ((List.range 32).map fun l => (base + l, W l)) sh with
  | error e => rw [hp] at hexec; simp [bind, Except.bind] at hexec
  | ok r => exact ⟨r, rfl⟩

/-- What a performed warp `ldmatrix.x4` names: each lane's row address and cell, aligned, off any
mbarrier, with its eight 16-bit columns written. -/
theorem ldm_exec_facts {L : Launch 𝕜} {sh sh' : CTAShared 𝕜} {base : Nat} (hb : base % 32 = 0)
    {W : Nat → Waiting 𝕜} {ds : List (Reg B32)} {a : Address B32}
    (hWi : ∀ l, (W l).instr = .ldmatrix false ds a) (hlen : ds.length = 4) {ths : List (Nat × Thread 𝕜)}
    (hexec : execWarp L ((List.range 32).map fun l => (base + l, W l)) sh = .ok (ths, sh')) :
    ∃ (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜),
      (∀ j, j < 32 → (W j).th.addr? a = some (q j)) ∧
      (∀ j, j < 32 → L.sharedCell (base + j) false (q j) = some (p j)) ∧
      (∀ j, j < 32 → p j % 16 = 0) ∧
      (∀ j, j < 32 → sh.mbarIn (p j) 16 = false) ∧
      (∀ j, j < 32 → ∀ c, c < 8 → sh.shared.load (p j + 2 * c) .w16 = some (V j c)) := by
  obtain ⟨r, hr⟩ := execWarp_ldm_perform hWi hexec
  have H := ldm_row_ok L sh base hb W ds a hWi hlen hr
  refine ⟨fun j => ((W j).th.addr? a).getD 0, fun j => (L.sharedCell (base + j) false (((W j).th.addr? a).getD 0)).getD 0,
    fun j c => (sh.shared.load ((L.sharedCell (base + j) false (((W j).th.addr? a).getD 0)).getD 0 + 2 * c) .w16).getD (.int 0),
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj c hc => ?_⟩
  all_goals obtain ⟨q0, p0, v, hq, hp, hal, hmb, hv⟩ := H j 0 hj (by omega)
  · simp [hq]
  · simp [hq, hp]
  · simp [hq, hp, hal]
  · simp [hq, hp, hmb]
  · obtain ⟨q1, p1, v1, hq1, hp1, -, -, hv1⟩ := H j c hj hc
    rw [hq] at hq1; cases hq1
    rw [hp] at hp1; cases hp1
    simp [hq, hp, hv1]

/-- The lanes' row facts at a warp's `ldmatrix.x4` that the CTA step performs. -/
theorem ldm_lane_facts {n : Nat} {L : Launch 𝕜} {s : SCTAConfig 𝕜 n} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)}
    {ths : List (Nat × Thread 𝕜)} {sh' : CTAShared 𝕜}
    (hn : t₀ / 32 * 32 + 32 ≤ n) (hgrp : group s.laneState t₀ = .ok (some ws))
    (hexec : execWarp L ws s.sh = .ok (ths, sh'))
    {g0 : GInstr} {k0 : List Stmt} (ht0 : t₀ < n) (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0)
    {ds : List (Reg B32)} {a : Address B32} (hg0 : g0.instr = .ldmatrix false ds a) (hlen : ds.length = 4)
    (huniq : ∀ t : Fin n, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0) :
    ∃ (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜),
      (∀ t : Fin n, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32))) ∧
      (∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j)) ∧
      (∀ j, j < 32 → p j % 16 = 0) ∧
      (∀ j, j < 32 → s.sh.mbarIn (p j) 16 = false) ∧
      (∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) := by
  have hkind : isLdmMma g0.instr = true := by rw [hg0]; rfl
  obtain ⟨W, hws, hWi, hWt⟩ := warp_lanes hn hgrp ht0 hc0 hkind huniq
  have hWi' : ∀ l, (W l).instr = .ldmatrix false ds a := fun l => by rw [hWi l, hg0]
  rw [hws] at hexec
  obtain ⟨q, p, V, hqW, hp, hal, hmb, hv⟩ := ldm_exec_facts (by omega) hWi' hlen hexec
  refine ⟨q, p, V, fun t ht => ?_, hp, hal, hmb, hv⟩
  rw [← (hWt t ht).1]
  exact hqW _ (Nat.mod_lt _ (by omega))
end Sol.Tc
