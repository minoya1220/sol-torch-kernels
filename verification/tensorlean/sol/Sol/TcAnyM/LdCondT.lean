import Sol.TcAnyM.LdTabT

/-! # The pipeline order of each `ldmatrix` row, for T tiles

At an `ldmatrix` in phase `p` reading tile `tile`, chunk `ch`: the copy (`8 tile + ch`) was issued before
the phase's opening barrier, its commit group was waited for before that barrier, and no later copy to
the same slot is issued before the phase's closing barrier. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.TermEquiv

/-- The pipeline order for copy `c` read at place `k`. -/
def LdOK (T k c : Nat) : Prop :=
  c < n_cp T ∧ 1 ≤ phT T k ∧ pos_cp c < pos_bar T (phT T k - 1) ∧
  cmT T (pos_cp c) < lwT T (pos_bar T (phT T k - 1) + 1) ∧
  ∀ c', c' < n_cp T → keyCp c' = keyCp c → c < c' → pos_bar T (phT T k) < pos_cp c'

theorem ph_eq {T p k : Nat} (h9 : 9 ≤ T) (hp : p + 1 < n_bar T) (h1 : pos_bar T p < k)
    (h2 : k ≤ pos_bar T (p + 1)) : phT T k = p + 1 :=
  cntT_between (E := endT T) (fun _ _ a b => pos_bar_lt h9 a b) (fun _ h => pos_bar_end h9 h)
    (fun _ hk => kdF_bar h9 hk) hp h1 h2

theorem pos_bar_trip {T p : Nat} (h2 : 2 ≤ p) (hp : p < T) : pos_bar T p = 1221 + 578 * (p - 2) := by
  unfold pos_bar; rw [if_neg (by omega), if_pos (by omega)]

theorem pos_bar_1 (T : Nat) : pos_bar T 1 = 551 := by simp [pos_bar, pre_bar]

theorem cm_after {T k : Nat} (h9 : 9 ≤ T) (h1 : pos_cm T (n_cm T - 1) < k) (h2 : k ≤ endT T) : cmT T k = n_cm T :=
  cntT_after (E := endT T) (fun _ _ a b => pos_cm_lt h9 a b) (fun _ h => pos_cm_end h9 h)
    (fun _ hk => kdF_cm h9 hk) (by unfold n_cm; omega) h1 h2

/-- After barrier `p` (1 to `T + 1`), the copy groups below `p` are done. -/
theorem lw_bar {T p : Nat} (h9 : 9 ≤ T) (hp1 : 1 ≤ p) (hp : p ≤ T + 1) : lwT T (pos_bar T p + 1) = p := by
  have hb : barLast T = 1221 + 578 * (T - 3) := rfl
  have hnw : nwT T (pos_bar T p + 1) = p := by
    rcases Nat.lt_or_ge p T with h | h
    · rcases Nat.eq_or_lt_of_le hp1 with rfl | hp2
      · rw [pos_bar_1]
        exact nw_between (p := 0) h9 (by unfold n_wt; omega) (by rw [pos_wt_0]; omega)
          (by rw [pos_wt_trip (by omega) (by omega)]; omega)
      · rw [pos_bar_trip (by omega) h]
        have e1 : pos_wt T (p - 1) = 1219 + 578 * (p - 2) := by rw [pos_wt_trip (by omega) (by omega)]; congr 1
        rw [show p = (p - 1) + 1 by omega]
        refine nw_between h9 (by unfold n_wt; omega) (by omega) ?_
        rcases Nat.lt_or_ge (p - 1 + 1) (1 + (T - 2)) with h' | h'
        · rw [pos_wt_trip (by omega) h']; omega
        · rw [pos_wt_tail h', show p - 1 + 1 - (1 + (T - 2)) = 0 by omega]; simp [tail_wt]; omega
    · have e0 : pos_wt T (T - 1) = barLast T + 518 := by
        rw [pos_wt_tail (by omega), show T - 1 - (1 + (T - 2)) = 0 by omega]; simp [tail_wt]
      have e1 : pos_wt T T = barLast T + 1038 := by
        rw [pos_wt_tail (by omega), show T - (1 + (T - 2)) = 1 by omega]; simp [tail_wt]
      have e2 : pos_wt T (T + 1) = barLast T + 1211 := by
        rw [pos_wt_tail (by omega), show T + 1 - (1 + (T - 2)) = 2 by omega]; simp [tail_wt]
      rcases Nat.eq_or_lt_of_le h with he | h'
      · rw [← he, pos_bar_T h9]
        have := nw_between (p := T - 1) (k := barLast T + 520 + 1) h9 (by unfold n_wt; omega) (by rw [e0]; omega)
          (by rw [show T - 1 + 1 = T by omega, e1]; omega)
        rw [this]; omega
      · have hpT : p = T + 1 := by omega
        subst hpT
        rw [pos_bar_tail h9 (j := 1) (by omega)]
        simp only [tail_bar, List.getD_cons_succ, List.getD_cons_zero]
        exact nw_between (p := T) h9 (by unfold n_wt; omega) (by rw [e1]; omega) (by rw [e2]; omega)
  unfold lwT
  rw [hnw, if_neg (by omega)]
  rcases Nat.lt_or_ge (p - 1) (T - 1) with h | h
  · rw [cm_wt h9 (by omega), depWt_trip h9 (by omega)]; omega
  · -- tail waits: wait `T - 1` and `T`, depth 1
    have hcm1 : pos_cm T T = barLast T + 176 := by
      rw [pos_cm_tail0 (by omega)]
    have hcm2 : pos_cm T (T + 1) = barLast T + 696 := by
      unfold pos_cm; rw [if_neg (by omega), if_neg (by omega), show T + 1 - (2 + (T - 2)) = 1 by omega]
      simp [tail_cm]
    have hdep : depWt T (p - 1) = 1 := by unfold depWt n_wt; rw [if_neg (by omega)]
    rw [hdep]
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · have hw : pos_wt T (p - 1) = barLast T + 518 := by
        rw [← he, pos_wt_tail (by omega), show T - 1 - (1 + (T - 2)) = 0 by omega]; simp [tail_wt]
      rw [hw, cm_between (p := T) h9 (by unfold n_cm; omega) (by rw [hcm1]; omega) (by rw [hcm2]; omega)]
      omega
    · have hw : pos_wt T (p - 1) = barLast T + 1038 := by
        rw [show p - 1 = T by omega, pos_wt_tail (by omega), show T - (1 + (T - 2)) = 1 by omega]; simp [tail_wt]
      rw [hw, cm_after h9 (by unfold n_cm; rw [show 2 + (T - 2) + 2 - 1 = T + 1 by omega, hcm2]; omega)
        (by unfold endT; omega)]
      unfold n_cm; omega

theorem pos_cp_tile {c : Nat} (h : 16 ≤ c) :
    846 + 578 * (c / 8 - 2) ≤ pos_cp c ∧ pos_cp c ≤ 846 + 578 * (c / 8 - 2) + 29 := by
  rw [pos_cp_trip h]
  have := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2
  omega

def preCpLo : Bool := (List.range 16).all fun c => decide (pre_cp.getD c 0 ≤ 378 + 131 * (c / 8))
theorem preCpLo_ok : preCpLo = true := by decide

theorem pos_cp_pre {c : Nat} (h : c < 16) : pos_cp c ≤ 378 + 131 * (c / 8) := by
  unfold pos_cp; rw [if_pos h]
  have := List.all_eq_true.mp preCpLo_ok c (List.mem_range.mpr h)
  simpa using this

/-- The pipeline order from its numeric facts: copy `8 tile + ch` in phase `p` (2 to `T + 2`). -/
theorem ld_ok_of {T k tile ch p : Nat} (h9 : 9 ≤ T) (hch : ch < 8) (htile : tile < T) (hp2 : 2 ≤ p)
    (hp : p ≤ T + 2) (hph : phT T k = p) (hlt : tile < p - 1) (hb : pos_cp (8 * tile + ch) < pos_bar T (p - 1))
    (hnext : 8 * tile + ch + 24 < n_cp T → pos_bar T p < pos_cp (8 * tile + ch + 24)) :
    LdOK T k (8 * tile + ch) := by
  have hn : n_cp T = 8 * T := rfl
  refine ⟨by omega, by omega, by rw [hph]; exact hb, ?_, fun c' hc' hkey hlt' => ?_⟩
  · rw [hph, cm_cp h9 (by omega), lw_bar h9 (by omega) (by omega)]; omega
  · unfold keyCp at hkey
    simp only [Prod.mk.injEq] at hkey
    have h24 : 8 * tile + ch + 24 ≤ c' := by omega
    rw [hph]
    rcases Nat.eq_or_lt_of_le h24 with he | hl
    · rw [← he]; exact hnext (by omega)
    · exact lt_trans (hnext (by omega)) (pos_cp_lt hl)


/-! ## Each `ldmatrix` place -/

def ldFamOK : Bool :=
  (preLd.all fun e => (decide (559 ≤ e.1 ∧ e.1 ≤ 571) || decide (802 ≤ e.1 ∧ e.1 ≤ 815)) && e.2.1 == 0) &&
  (tripLd.all fun e => (decide (129 ≤ e.1 ∧ e.1 ≤ 247) && e.2.1 == 0) ||
    (decide (383 ≤ e.1 ∧ e.1 ≤ 547) && e.2.1 == 1)) &&
  (tailLd.all fun e => (decide (8 ≤ e.1 ∧ e.1 ≤ 392) && e.2.1 == 2) ||
    (decide (528 ≤ e.1 ∧ e.1 ≤ 912) && e.2.1 == 1) || (decide (1048 ≤ e.1 ∧ e.1 ≤ 1060) && e.2.1 == 3))

theorem ldFamOK_ok : ldFamOK = true := by decide

/-- The key tables' `ldmatrix` places are the tile tables' places, with their sites. -/
def ldKeyOK : Bool :=
  (preK.all fun e => e.2.1 != .ldm || (preLd.lookup e.1).map (·.2) == some e.2.2) &&
  (tripK.all fun e => e.2.1 != .ldm || (tripLd.lookup e.1).map (·.2) == some e.2.2.1) &&
  (tailK.all fun e => e.2.1 != .ldm || (tailLd.lookup e.1).map (·.2) == some e.2.2.1)

theorem ldKeyOK_ok : ldKeyOK = true := by decide

theorem lookup_mem' {κ α : Type} [BEq κ] [LawfulBEq κ] {L : List (κ × α)} {o : κ} {x : α}
    (h : L.lookup o = some x) : (o, x) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons y L ih =>
    obtain ⟨a, b⟩ := y
    simp only [List.lookup] at h
    split at h
    · rename_i he; simp only [beq_iff_eq] at he; subst he
      simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Every `ldmatrix` place: each chunk's copy of the tile it reads is in pipeline order. -/
theorem ld_ok {T k s : Nat} {n : Option Nat} (h9 : 9 ≤ T) (hkey : keyF T k = some (.ldm, s, n)) {ch : Nat}
    (hch : ch < 8) : LdOK T k (8 * ldTile T k + ch) := by
  have hF := ldFamOK_ok
  have hK := ldKeyOK_ok
  simp only [ldFamOK, ldKeyOK, Bool.and_eq_true] at hF hK
  obtain ⟨⟨hFp, hFt⟩, hFl⟩ := hF
  obtain ⟨⟨hKp, hKt⟩, hKl⟩ := hK
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  have hn : n_cp T = 8 * T := rfl
  by_cases h1 : k < 846
  · rw [keyF_lt h1] at hkey
    cases hx : preK.lookup k with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hm := List.all_eq_true.mp hKp _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      cases hy : preLd.lookup k with
      | none => rw [hy] at hm; cases hm
      | some y =>
        have hf := List.all_eq_true.mp hFp _ (lookup_mem' hy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
        have ht : ldTile T k = 0 := by unfold ldTile; rw [if_pos h1]
        rw [ht]
        have hph : phT T k = 2 := ph_eq (p := 1) h9 (by unfold n_bar; omega) (by rw [pos_bar_1]; omega)
          (by rw [pos_bar_trip (by omega) (by omega)]; omega)
        refine ld_ok_of h9 hch (by omega) le_rfl (by omega) hph (by omega) ?_ (fun _ => ?_)
        · rw [pos_bar_1]; have := pos_cp_pre (c := 8 * 0 + ch) (by omega); omega
        · rw [pos_bar_trip (by omega) (by omega)]
          have := (pos_cp_tile (c := 8 * 0 + ch + 24) (by omega)).1
          rw [show (8 * 0 + ch + 24) / 8 = 3 by omega] at this; omega
  by_cases h2 : k ≤ barLast T
  · rw [keyF_trip (by omega) h2] at hkey
    set i := (k - 846) / 578 with hi
    set off := (k - 846) % 578 with hoff
    have hk : k = 846 + 578 * i + off := by omega
    cases hx : tripK.lookup off with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hm := List.all_eq_true.mp hKt _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      cases hy : tripLd.lookup off with
      | none => rw [hy] at hm; cases hm
      | some y =>
        have hf := List.all_eq_true.mp hFt _ (lookup_mem' hy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
        have ht : ldTile T k = i + y.1 := by
          unfold ldTile; rw [if_neg h1, if_pos h2, ← hoff, hy]; simp [← hi]
        rw [ht]
        rcases hf with ⟨hr, hd⟩ | ⟨hr, hd⟩
        · rw [hd, Nat.add_zero]
          have hiT : i + 3 ≤ T := by omega
          have hph : phT T k = i + 2 := by
            refine ph_eq (p := i + 1) h9 (by unfold n_bar; omega) ?_ ?_
            · rcases Nat.eq_zero_or_pos i with h0 | h0
              · rw [h0, pos_bar_1]; omega
              · rw [pos_bar_trip (by omega) (by omega)]; omega
            · rw [pos_bar_trip (by omega) (by omega)]; omega
          refine ld_ok_of h9 hch (by omega) (by omega) (by omega) hph (by omega) ?_ (fun _ => ?_)
          · rw [show i + 2 - 1 = i + 1 by omega]
            rcases Nat.lt_or_ge i 2 with hi2 | hi2
            · have := pos_cp_pre (c := 8 * i + ch) (by omega)
              rcases Nat.eq_zero_or_pos i with h0 | h0
              · rw [h0, pos_bar_1]; rw [h0] at this; omega
              · rw [pos_bar_trip (by omega) (by omega)]; omega
            · rw [pos_bar_trip (by omega) (by omega)]
              have := (pos_cp_tile (c := 8 * i + ch) (by omega)).2
              rw [show (8 * i + ch) / 8 = i by omega] at this; omega
          · rw [pos_bar_trip (by omega) (by omega)]
            have := (pos_cp_tile (c := 8 * i + ch + 24) (by omega)).1
            rw [show (8 * i + ch + 24) / 8 = i + 3 by omega] at this; omega
        · rw [hd]
          have hiT : i + 4 ≤ T := by omega
          have hph : phT T k = i + 3 := by
            refine ph_eq (p := i + 2) h9 (by unfold n_bar; omega) ?_ ?_
            · rw [pos_bar_trip (by omega) (by omega)]; omega
            · rw [pos_bar_trip (by omega) (by omega)]; omega
          refine ld_ok_of h9 hch (by omega) (by omega) (by omega) hph (by omega) ?_ (fun _ => ?_)
          · rw [show i + 3 - 1 = i + 2 by omega, pos_bar_trip (by omega) (by omega)]
            rcases Nat.lt_or_ge (i + 1) 2 with hi2 | hi2
            · have := pos_cp_pre (c := 8 * (i + 1) + ch) (by omega); omega
            · have := (pos_cp_tile (c := 8 * (i + 1) + ch) (by omega)).2
              rw [show (8 * (i + 1) + ch) / 8 = i + 1 by omega] at this; omega
          · rw [pos_bar_trip (by omega) (by omega)]
            have := (pos_cp_tile (c := 8 * (i + 1) + ch + 24) (by omega)).1
            rw [show (8 * (i + 1) + ch + 24) / 8 = i + 4 by omega] at this; omega
  · rw [keyF_tail (by omega)] at hkey
    set off := k - barLast T with hoff
    cases hx : tailK.lookup off with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hm := List.all_eq_true.mp hKl _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      cases hy : tailLd.lookup off with
      | none => rw [hy] at hm; cases hm
      | some y =>
        have hf := List.all_eq_true.mp hFl _ (lookup_mem' hy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
        have ht : ldTile T k = T - y.1 := by
          unfold ldTile; rw [if_neg h1, if_neg h2, ← hoff, hy]; simp
        rw [ht]
        have hbT : pos_bar T (T - 1) = barLast T := by rw [pos_bar_trip (by omega) (by omega)]; omega
        have hb0 : pos_bar T T = barLast T + 520 := pos_bar_T h9
        have hb1 : pos_bar T (T + 1) = barLast T + 1040 := by
          rw [pos_bar_tail h9 (j := 1) (by omega)]; simp [tail_bar]
        have hb2 : pos_bar T (T + 2) = barLast T + 1213 := by
          rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
        rcases hf with (⟨hr, hd⟩ | ⟨hr, hd⟩) | ⟨hr, hd⟩
        · rw [hd]
          have hph : phT T k = T := by
            have := ph_eq (p := T - 1) (k := k) h9 (by unfold n_bar; omega) (by rw [hbT]; omega)
              (by rw [show T - 1 + 1 = T by omega, hb0]; omega)
            rw [this]; omega
          refine ld_ok_of h9 hch (by omega) (by omega) (by omega) hph (by omega) ?_ (fun h => by omega)
          rw [hbT]
          have := (pos_cp_tile (c := 8 * (T - 2) + ch) (by omega)).2
          rw [show (8 * (T - 2) + ch) / 8 = T - 2 by omega] at this; omega
        · rw [hd]
          have hph : phT T k = T + 1 := ph_eq (p := T) h9 (by unfold n_bar; omega) (by rw [hb0]; omega)
            (by rw [hb1]; omega)
          refine ld_ok_of h9 hch (by omega) (by omega) (by omega) hph (by omega) ?_ (fun h => by omega)
          rw [show T + 1 - 1 = T by omega, hb0]
          have := (pos_cp_tile (c := 8 * (T - 1) + ch) (by omega)).2
          rw [show (8 * (T - 1) + ch) / 8 = T - 1 by omega] at this; omega
        · rw [hd]
          have hph : phT T k = T + 2 := ph_eq (p := T + 1) h9 (by unfold n_bar; omega) (by rw [hb1]; omega)
            (by rw [hb2]; omega)
          refine ld_ok_of h9 hch (by omega) (by omega) (by omega) hph (by omega) ?_ (fun h => by omega)
          rw [show T + 2 - 1 = T + 1 by omega, hb1]
          have := (pos_cp_tile (c := 8 * (T - 3) + ch) (by omega)).2
          rw [show (8 * (T - 3) + ch) / 8 = T - 3 by omega] at this; omega


/-! ## The slot each row reads -/

theorem ldStage_mod (s n : Nat) : ldStage s n = ldStage s (n % 3) := by
  unfold ldStage; split_ifs <;> omega

def ldStageOK : Bool :=
  (preK.all fun e => e.2.1 != .ldm || ldStage e.2.2 0 == 0) &&
  (tripK.all fun e => e.2.1 != .ldm || (List.range 3).all fun r =>
    ldStage e.2.2.1 (e.2.2.2 + r) == (r + ((tripLd.lookup e.1).map (·.1)).getD 0) % 3) &&
  (tailK.all fun e => e.2.1 != .ldm || [9, 10, 11].all fun T' =>
    ldStage e.2.2.1 (tOcc T' e.2.2.2) == (T' - ((tailLd.lookup e.1).map (·.1)).getD 0) % 3)

theorem ldStageOK_ok : ldStageOK = true := by decide

/-- At an `ldmatrix` place, the stage its occurrence reads is the read tile's. -/
theorem ld_stage {T k s n : Nat} (h9 : 9 ≤ T) (hkey : keyF T k = some (.ldm, s, some n)) :
    ldStage s n = ldTile T k % 3 := by
  have hS := ldStageOK_ok
  simp only [ldStageOK, Bool.and_eq_true] at hS
  obtain ⟨⟨hSp, hSt⟩, hSl⟩ := hS
  by_cases h1 : k < 846
  · rw [keyF_lt h1] at hkey
    cases hx : preK.lookup k with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      obtain ⟨h1', h2', h3'⟩ := hkey
      have hm := List.all_eq_true.mp hSp _ (lookup_mem' hx)
      simp only [h1', bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      rw [← h2', ← h3', hm]; unfold ldTile; rw [if_pos h1]
  by_cases h2 : k ≤ barLast T
  · rw [keyF_trip (by omega) h2] at hkey
    cases hx : tripK.lookup ((k - 846) % 578) with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      obtain ⟨h1', h2', h3'⟩ := hkey
      have hm := List.all_eq_true.mp hSt _ (lookup_mem' hx)
      simp only [h1', bne_self_eq_false, Bool.false_or] at hm
      have hr := List.all_eq_true.mp hm ((k - 846) / 578 % 3) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      simp only [beq_iff_eq] at hr
      rw [← h2', ← h3', ldStage_mod, show (x.2.2 + (k - 846) / 578) % 3 = (x.2.2 + (k - 846) / 578 % 3) % 3 by omega,
        ← ldStage_mod, hr]
      unfold ldTile; rw [if_neg h1, if_pos h2]; omega
  · rw [keyF_tail (by omega)] at hkey
    cases hx : tailK.lookup (k - barLast T) with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      obtain ⟨h1', h2', h3'⟩ := hkey
      have hm := List.all_eq_true.mp hSl _ (lookup_mem' hx)
      simp only [h1', bne_self_eq_false, Bool.false_or] at hm
      have ht := List.all_eq_true.mp tailK_ok _ (lookup_mem' hx)
      have hF := ldFamOK_ok
      simp only [ldFamOK, Bool.and_eq_true] at hF
      set T' := 9 + (T - 9) % 3 with hT'
      have hT'm : T' ∈ [9, 10, 11] := by simp only [List.mem_cons, List.not_mem_nil]; omega
      have hr := List.all_eq_true.mp hm T' hT'm
      simp only [beq_iff_eq] at hr
      have hd : ((tailLd.lookup (k - barLast T)).map (·.1)).getD 0 ≤ 3 := by
        cases hy : tailLd.lookup (k - barLast T) with
        | none => simp
        | some y =>
          have := List.all_eq_true.mp hF.2 _ (lookup_mem' hy)
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
          simp only [Option.map_some, Option.getD_some]; omega
      unfold ldTile; rw [if_neg h1, if_neg h2]
      rw [← h2', ← h3']
      simp only at ht hr
      cases hdo : x.2.2 with
      | none =>
        rw [hdo] at ht hr; simp only [tOcc] at hr ⊢; rw [hr]; omega
      | some d =>
        rw [hdo] at ht hr
        simp only [decide_eq_true_eq] at ht
        simp only [tOcc] at hr ⊢
        rw [ldStage_mod, show (T - d) % 3 = (T' - d) % 3 by omega, ← ldStage_mod, hr]
        omega


/-! ## Each row's address is its copy's slot -/

theorem tripK_base : tripK.all (fun e => decide (e.2.2.2 ≤ 1)) = true := by decide

/-- A key's occurrence is at most `T`. -/
theorem keyF_occ_le {T k : Nat} {kd : Kd} {s n : Nat} (h9 : 9 ≤ T) (h : keyF T k = some (kd, s, some n)) : n ≤ T := by
  by_cases h1 : k < 846
  · rw [keyF_lt h1] at h
    cases hx : preK.lookup k <;> rw [hx] at h <;> simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq, Option.map_none] at h
    omega
  by_cases h2 : k ≤ barLast T
  · rw [keyF_trip (by omega) h2] at h
    cases hx : tripK.lookup ((k - 846) % 578) with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have := List.all_eq_true.mp tripK_base _ (lookup_mem' hx)
      simp only [decide_eq_true_eq] at this
      unfold barLast at h2; omega
  · rw [keyF_tail (by omega)] at h
    cases hx : tailK.lookup (k - barLast T) with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.2]; unfold tOcc; split <;> omega

/-- The loop `ldmatrix` sites have recorded entries at every occurrence below 16; the prologue's
sites are not in the loop. -/
def ldBaseOK : Bool :=
  (tripK.all fun e => e.2.1 != .ldm || (List.range 16).all fun n => (TL.ldm.lookup (e.2.2.1, n)).isSome) &&
  (tailK.all fun e => e.2.1 != .ldm || (List.range 16).all fun n => (TL.ldm.lookup (e.2.2.1, n)).isSome)

set_option maxRecDepth 10000 in
theorem ldBaseOK_ok : ldBaseOK = true := by decide

theorem ldm_mem_site {e : (Nat × Nat) × SymTerm} (he : e ∈ TL.ldm) : ldSites.contains e.1.1 = true := by
  have := List.all_eq_true.mp ldAddrOK_ok e he
  simp only [ldEntOK, Bool.and_eq_true] at this
  exact this.1.2

theorem ldm_entry_addr {e : (Nat × Nat) × SymTerm} (he : e ∈ TL.ldm) {t : Nat} (ht : t < 128) :
    rn (ρL 768) e.2 = e.2 ∧
    evalTidOnly t e.2 = some (dstK (ldOC e.1.1 t).1 (ldStage e.1.1 e.1.2, (ldOC e.1.1 t).2) : Int) := by
  have := List.all_eq_true.mp ldAddrOK_ok e he
  simp only [ldEntOK, Bool.and_eq_true] at this
  obtain ⟨⟨h1, -⟩, h3⟩ := this
  refine ⟨(symTermEq_iff _ _).mp h1, ?_⟩
  have := List.all_eq_true.mp h3 t (List.mem_range.mpr ht)
  simpa using this

theorem ldOC_lt {s t : Nat} (hs : ldSites.contains s = true) (ht : t < 128) : (ldOC s t).1 < 128 ∧ (ldOC s t).2 < 8 := by
  have := List.all_eq_true.mp ldOCOK_ok s (by simpa using hs)
  have := List.all_eq_true.mp this t (List.mem_range.mpr ht)
  simpa using this

theorem ldmX_eq (M : Nat) : (TLx M).ldm = genTab TL.ldm ldmSh 16 (loopSites TL.ldm) M := rfl

/-- At an `ldmatrix` place with run table entry `A`: thread `t`'s row address is the slot of its copy. -/
theorem ld_addr {M T k s n : Nat} {A : SymTerm} (hM : Mroom M) (h9 : 9 ≤ T) (h4 : T ≤ 1000)
    (hkey : keyF T k = some (.ldm, s, some n)) (hA : (TLx M).ldm.lookup (s, n) = some A) {t : Nat} (ht : t < 128) :
    (ldCopy T k t).1 < 128 ∧ evalTidOnly t A = some (dstK (ldCopy T k t).1 (keyCp (ldCopy T k t).2) : Int) := by
  have hcopy : ldCopy T k t = ((ldOC s t).1, 8 * ldTile T k + (ldOC s t).2) := by
    unfold ldCopy; rw [hkey]; rfl
  have hst := ld_stage h9 hkey
  have hnT := keyF_occ_le h9 hkey
  unfold Mroom Mmax at hM
  -- the entry at a recorded occurrence `n0` with the same stage
  have key : ∀ n0 A0, TL.ldm.lookup (s, n0) = some A0 → ldStage s n0 = ldStage s n →
      evalTidOnly t A = evalTidOnly t A0 →
      (ldCopy T k t).1 < 128 ∧ evalTidOnly t A = some (dstK (ldCopy T k t).1 (keyCp (ldCopy T k t).2) : Int) := by
    intro n0 A0 h0 hs0 he
    have hm := lookup_mem' h0
    have hsite : ldSites.contains s = true := ldm_mem_site hm
    obtain ⟨hlo, hch⟩ := ldOC_lt hsite ht
    obtain ⟨-, hev⟩ := ldm_entry_addr hm ht
    refine ⟨by rw [hcopy]; exact hlo, ?_⟩
    rw [he, hev, hcopy]
    simp only
    have hk : keyCp (8 * ldTile T k + (ldOC s t).2) = (ldStage s n0, (ldOC s t).2) := by
      unfold keyCp; rw [hs0, hst]; ext <;> simp only <;> omega
    rw [hk]
  by_cases hn16 : n < 16
  · rw [ldmX_eq, lookup_genTab_lo' hn16] at hA
    exact key n A hA rfl rfl
  · -- a loop site: its recorded entries
    have hB := ldBaseOK_ok
    simp only [ldBaseOK, Bool.and_eq_true] at hB
    have hloop : ∀ n0, n0 < 16 → (TL.ldm.lookup (s, n0)).isSome = true := by
      intro n0 hn0
      by_cases h1 : k < 846
      · rw [keyF_lt h1] at hkey
        cases hx : preK.lookup k <;> rw [hx] at hkey <;> simp only [Option.map_some, Option.some.injEq,
          Prod.mk.injEq, reduceCtorEq, Option.map_none] at hkey
        omega
      by_cases h2 : k ≤ barLast T
      · rw [keyF_trip (by omega) h2] at hkey
        cases hx : tripK.lookup ((k - 846) % 578) with
        | none => rw [hx] at hkey; cases hkey
        | some x =>
          rw [hx] at hkey
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
          have := List.all_eq_true.mp hB.1 _ (lookup_mem' hx)
          simp only [hkey.1, bne_self_eq_false, Bool.false_or] at this
          rw [← hkey.2.1]; exact List.all_eq_true.mp this n0 (List.mem_range.mpr hn0)
      · rw [keyF_tail (by omega)] at hkey
        cases hx : tailK.lookup (k - barLast T) with
        | none => rw [hx] at hkey; cases hkey
        | some x =>
          rw [hx] at hkey
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
          have := List.all_eq_true.mp hB.2 _ (lookup_mem' hx)
          simp only [hkey.1, bne_self_eq_false, Bool.false_or] at this
          rw [← hkey.2.1]; exact List.all_eq_true.mp this n0 (List.mem_range.mpr hn0)
    set n0 := 13 + (n - 13) % 3 with hn0
    set j := (n - n0) / 3 with hj
    have hnj : n0 + 3 * j = n := by omega
    obtain ⟨A0, hA0⟩ := Option.isSome_iff_exists.mp (hloop n0 (by omega))
    have hb : (TLx M).ldm.lookup (s, n0) = some A0 := by rw [ldmX_eq, lookup_genTab_lo' (by omega)]; exact hA0
    have hx := ldmX_perN j (show 1 ≤ n0 by omega) (by omega) hb
    rw [hnj, hA] at hx
    simp only [Option.some.injEq] at hx
    obtain ⟨hfix, -⟩ := ldm_entry_addr (lookup_mem' hA0) ht
    refine key n0 A0 hA0 ?_ ?_
    · rw [ldStage_mod, ldStage_mod s n, show n0 % 3 = n % 3 by omega]
    · rw [hx, rn_fix_any hfix]


/-! ## The rows hold their copies' values -/

theorem lw_step {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) : lwT T k ≤ lwT T (k + 1) := by
  rw [lw_succ h9 hk]
  unfold kdT
  cases h : kdF T k with
  | none => simp
  | some kd =>
    cases kd with
    | wait n =>
      simp only [Option.getD_some]
      obtain ⟨hp, hpos, hn⟩ := wt_at h9 hk h
      show (if nwT T k = 0 then 0 else cmT T (pos_wt T (nwT T k - 1)) - depWt T (nwT T k - 1)) ≤ cmT T k - n
      split
      · omega
      · rename_i h0
        have hdep : depWt T (nwT T k - 1) = 1 := by unfold depWt; rw [if_neg (by omega)]
        rw [hdep]
        have hlt : pos_wt T (nwT T k - 1) < k := by
          have := pos_wt_lt h9 (show nwT T k - 1 < nwT T k by omega) hp; omega
        have hmc : cmT T (pos_wt T (nwT T k - 1)) ≤ cmT T k := cntT_mono _ _ hlt.le
        have : n ≤ 1 := by rw [hn]; unfold depWt; split <;> omega
        omega
    | _ => simp

theorem lw_monoT {T a b : Nat} (h9 : 9 ≤ T) (hab : a ≤ b) (hb : b ≤ endT T) : lwT T a ≤ lwT T b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (lw_step h9 (by omega))

/-- In phase `p ≥ 1` a place is past barrier `p - 1`. -/
theorem ph_lo {T k p : Nat} (h9 : 9 ≤ T) (hp : phT T k = p) (h1 : 1 ≤ p) (hpn : p ≤ n_bar T) : pos_bar T (p - 1) < k := by
  by_contra hge
  have hm := cntT_mono (· == .bar) T (show k ≤ pos_bar T (p - 1) by omega)
  rw [cnt_bar h9 (by omega)] at hm
  unfold phT at hp
  omega

/-! ## A site's `ldmatrix` places lie in distinct phases -/

/-- The tail's phase step at distance `d` past the last trip barrier. -/
def tb (d : Nat) : Nat := if d ≤ 520 then 0 else if d ≤ 1040 then 1 else 2

/-- An `ldmatrix` place's family, phase and site. -/
theorem ld_fam {T k s : Nat} {n : Option Nat} (h9 : 9 ≤ T) (hkey : keyF T k = some (.ldm, s, n)) :
    (k < 846 ∧ phT T k = 2 ∧ ∃ y, preLd.lookup k = some y ∧ y.2 = s) ∨
    (846 ≤ k ∧ k ≤ barLast T ∧ ∃ y, tripLd.lookup ((k - 846) % 578) = some y ∧ y.2 = s ∧
      phT T k = (k - 846) / 578 + 2 + y.1 ∧ (k - 846) / 578 + 3 + y.1 ≤ T) ∨
    (barLast T < k ∧ ∃ y, tailLd.lookup (k - barLast T) = some y ∧ y.2 = s ∧ phT T k = T + tb (k - barLast T)) := by
  have hF := ldFamOK_ok
  have hK := ldKeyOK_ok
  simp only [ldFamOK, ldKeyOK, Bool.and_eq_true] at hF hK
  obtain ⟨⟨hFp, hFt⟩, hFl⟩ := hF
  obtain ⟨⟨hKp, hKt⟩, hKl⟩ := hK
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  by_cases h1 : k < 846
  · left
    rw [keyF_lt h1] at hkey
    cases hx : preK.lookup k with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hm := List.all_eq_true.mp hKp _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      cases hy : preLd.lookup k with
      | none => rw [hy] at hm; cases hm
      | some y =>
        have hf := List.all_eq_true.mp hFp _ (lookup_mem' hy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
        have hph : phT T k = 2 := ph_eq (p := 1) h9 (by unfold n_bar; omega) (by rw [pos_bar_1]; omega)
          (by rw [pos_bar_trip (by omega) (by omega)]; omega)
        rw [hy] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        exact ⟨h1, hph, y, rfl, by rw [hm, hkey.2.1]⟩
  by_cases h2 : k ≤ barLast T
  · right; left
    rw [keyF_trip (by omega) h2] at hkey
    set i := (k - 846) / 578 with hi
    set off := (k - 846) % 578 with hoff
    have hk : k = 846 + 578 * i + off := by omega
    cases hx : tripK.lookup off with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hm := List.all_eq_true.mp hKt _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      cases hy : tripLd.lookup off with
      | none => rw [hy] at hm; cases hm
      | some y =>
        have hf := List.all_eq_true.mp hFt _ (lookup_mem' hy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
        rw [hy] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        have hs : y.2 = s := by rw [hm, hkey.2.1]
        refine ⟨by omega, h2, y, rfl, hs, ?_⟩
        rcases hf with ⟨hr, hd⟩ | ⟨hr, hd⟩
        · rw [hd, Nat.add_zero]
          have hiT : i + 3 ≤ T := by omega
          refine ⟨ph_eq (p := i + 1) h9 (by unfold n_bar; omega) ?_ ?_, hiT⟩
          · rcases Nat.eq_zero_or_pos i with h0 | h0
            · rw [h0, pos_bar_1]; omega
            · rw [pos_bar_trip (by omega) (by omega)]; omega
          · rw [pos_bar_trip (by omega) (by omega)]; omega
        · rw [hd]
          have hiT : i + 4 ≤ T := by omega
          refine ⟨?_, by omega⟩
          rw [show i + 2 + 1 = (i + 2) + 1 from rfl]
          refine ph_eq (p := i + 2) h9 (by unfold n_bar; omega) ?_ ?_
          · rw [pos_bar_trip (by omega) (by omega)]; omega
          · rw [pos_bar_trip (by omega) (by omega)]; omega
  · right; right
    rw [keyF_tail (by omega)] at hkey
    set off := k - barLast T with hoff
    cases hx : tailK.lookup off with
    | none => rw [hx] at hkey; cases hkey
    | some x =>
      rw [hx] at hkey
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkey
      have hm := List.all_eq_true.mp hKl _ (lookup_mem' hx)
      simp only [hkey.1, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hm
      cases hy : tailLd.lookup off with
      | none => rw [hy] at hm; cases hm
      | some y =>
        have hf := List.all_eq_true.mp hFl _ (lookup_mem' hy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
        rw [hy] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        refine ⟨by omega, y, rfl, by rw [hm, hkey.2.1], ?_⟩
        have hbT : pos_bar T (T - 1) = barLast T := by rw [pos_bar_trip (by omega) (by omega)]; omega
        have hb0 : pos_bar T T = barLast T + 520 := pos_bar_T h9
        have hb1 : pos_bar T (T + 1) = barLast T + 1040 := by
          rw [pos_bar_tail h9 (j := 1) (by omega)]; simp [tail_bar]
        have hb2 : pos_bar T (T + 2) = barLast T + 1213 := by
          rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
        unfold tb
        rcases hf with (⟨hr, hd⟩ | ⟨hr, hd⟩) | ⟨hr, hd⟩
        · rw [if_pos (by omega)]
          have := ph_eq (p := T - 1) (k := k) h9 (by unfold n_bar; omega) (by rw [hbT]; omega)
            (by rw [show T - 1 + 1 = T by omega, hb0]; omega)
          rw [this]; omega
        · rw [if_neg (by omega), if_pos (by omega)]
          exact ph_eq (p := T) h9 (by unfold n_bar; omega) (by rw [hb0]; omega) (by rw [hb1]; omega)
        · rw [if_neg (by omega), if_neg (by omega)]
          exact ph_eq (p := T + 1) h9 (by unfold n_bar; omega) (by rw [hb1]; omega) (by rw [hb2]; omega)

/-- The tables' site facts: each family names a site once per phase, and the prologue shares no
site with a trip's first-phase loads. -/
def ldSiteOK : Bool :=
  (preLd.map (·.2.2)).Nodup && (tripLd.map (·.2.2)).Nodup && (tailLd.map fun e => (e.2.2, tb e.1)).Nodup &&
  (preLd.all fun e => tripLd.all fun e' => e'.2.1 != 0 || e.2.2 != e'.2.2)

theorem ldSiteOK_ok : ldSiteOK = true := by decide

theorem lookup_inj {β : Type} {L : List (Nat × Nat × Nat)} {g : Nat × Nat × Nat → β} (hnd : (L.map g).Nodup)
    {a b : Nat} {y y' : Nat × Nat} (ha : L.lookup a = some y) (hb : L.lookup b = some y')
    (hg : g (a, y) = g (b, y')) : a = b ∧ y = y' := by
  have := List.inj_on_of_nodup_map hnd (lookup_mem' ha) (lookup_mem' hb) hg
  exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

/-- Two `ldmatrix` places at one site in one phase are one place. -/
theorem ld_uniqT {T k k' s : Nat} {n n' : Option Nat} (h9 : 9 ≤ T) (hk : keyF T k = some (.ldm, s, n))
    (hk' : keyF T k' = some (.ldm, s, n')) (hp : phT T k = phT T k') : k = k' := by
  have hS := ldSiteOK_ok
  simp only [ldSiteOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hS
  obtain ⟨⟨⟨hpre, htrip⟩, htail⟩, hcross⟩ := hS
  have hbL : barLast T = 1221 + 578 * (T - 3) := rfl
  rcases ld_fam h9 hk with ⟨a1, a2, y, a3, a4⟩ | ⟨a1, a2, y, a3, a4, a5, a6⟩ | ⟨a1, y, a3, a4, a5⟩ <;>
  rcases ld_fam h9 hk' with ⟨b1, b2, y', b3, b4⟩ | ⟨b1, b2, y', b3, b4, b5, b6⟩ | ⟨b1, y', b3, b4, b5⟩
  · exact (lookup_inj (g := (·.2.2)) hpre a3 b3 (by simp [a4, b4])).1
  · -- prologue against a trip
    exfalso
    have h0 : (k' - 846) / 578 + y'.1 = 0 := by omega
    have hy0 : y'.1 = 0 := by omega
    have := hcross _ (lookup_mem' a3) _ (lookup_mem' b3)
    simp only [hy0, not_true_eq_false, false_or] at this
    exact this (by rw [a4, b4])
  · exfalso; omega
  · exfalso
    have h0 : (k - 846) / 578 + y.1 = 0 := by omega
    have hy0 : y.1 = 0 := by omega
    have := hcross _ (lookup_mem' b3) _ (lookup_mem' a3)
    simp only [hy0, not_true_eq_false, false_or] at this
    exact this (by rw [a4, b4])
  · obtain ⟨ho, hy⟩ := lookup_inj (g := (·.2.2)) htrip a3 b3 (by simp [a4, b4])
    rw [hy] at a5
    omega
  · exfalso; unfold tb at b5; split at b5 <;> (try split at b5) <;> omega
  · exfalso; omega
  · exfalso; unfold tb at a5; split at a5 <;> (try split at a5) <;> omega
  · have hd := (lookup_inj (g := fun e => (e.2.2, tb e.1)) htail a3 b3 (by simp only [a4, b4]; congr 1; omega)).1
    omega

section Holds
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat} {M T T0 m : Nat}

theorem pos_bar_mono {T p q : Nat} (h9 : 9 ≤ T) (hpq : p ≤ q) (hq : q < n_bar T) : pos_bar T p ≤ pos_bar T q := by
  rcases Nat.eq_or_lt_of_le hpq with h | h
  · rw [h]
  · exact (pos_bar_lt h9 h hq).le

/-- At an `ldmatrix` in phase `p` (2 to `T + 2`) whose copy `cp` is in pipeline order, the copy's slot holds
its global values, for every owner. -/
theorem ld_holdsT (h9 : 9 ≤ T) (hdst : ∀ o q, dst o q = dstT T o q) {ths : Fin 128 → SThread 𝕜}
    {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths loc ks δ p)
    {k cp : Nat} (hok : LdOK T k cp) (hph : phT T k = p) (hp2 : p ≤ T + 2) (o : Fin 128) :
    ChunkHoldsT M₀ loc.shared (dst o (pos_cp cp)) (src o (pos_cp cp)) := by
  obtain ⟨hc, h1, hb, hlw, hlast⟩ := hok
  rw [hph] at h1 hb hlw hlast
  have hnb : n_bar T = T + 4 := by unfold n_bar; omega
  have hbT : pos_bar T (T + 2) = barLast T + 1213 := by
    rw [pos_bar_tail h9 (j := 2) (by omega)]; simp [tail_bar]
  -- every thread stands past barrier `p - 1` and at most one past barrier `p`
  have hrange : ∀ i, pos_bar T (p - 1) < ks i ∧ ks i ≤ pos_bar T p + 1 := by
    intro i
    rcases hG.stand i with ⟨hphs, hle, -⟩ | ⟨-, hk, -⟩
    · exact ⟨ph_lo h9 hphs h1 (by omega), by have := hle (by omega); omega⟩
    · exact ⟨by rw [hk]; have := pos_bar_lt h9 (show p - 1 < p by omega) (by omega); omega, by omega⟩
  have hall : ∀ i, ks i < epiT T := by
    intro i
    have := (hrange i).2
    have := pos_bar_mono h9 (show p ≤ T + 2 by omega) (by omega)
    unfold epiT; omega
  set q := pos_cp cp with hqdef
  have hq : IsCp T q := ⟨cp, hc, rfl⟩
  have hqk : q < ks o := lt_trans hb (hrange o).1
  have hlat : LatestT T q (ks o) := by
    intro q' hq' hlt1 hlt2 hkey
    obtain ⟨c', hc', rfl⟩ := hq'
    rw [keyOfT_cp h9 hc', keyOfT_cp h9 hc] at hkey
    have hcc : cp < c' := by
      rcases Nat.lt_or_ge cp c' with h | h
      · exact h
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · rw [h'] at hlt1; omega
        · have := pos_cp_lt h'; omega
    have := hlast c' hc' hkey hcc
    have := (hrange o).2
    omega
  have hnot : opOfT src dst T δ o q (ks o) ∉ loc.inflight := by
    intro hin
    obtain ⟨o', q', hq', hq'k, hop, hlat', hwait⟩ := hG.infl _ hin
    simp only [opOfT, AsyncOp.asyncCopy.injEq] at hop
    obtain ⟨-, hdd, -, -, hoo', -⟩ := hop
    have ho' : o' = o := Fin.ext hoo'.symm
    subst ho'
    have hkey : keyOfT T q' = keyOfT T q := by
      by_contra hne
      have := dst_disjT h9 o' o' hq hq' (fun h => hne h.2)
      rw [← hdst, ← hdst] at this
      omega
    have hqq : q' = q := by
      rcases Nat.lt_trichotomy q q' with h | h | h
      · exact absurd hkey (hlat q' hq' h hq'k)
      · exact h.symm
      · exact absurd hkey.symm (hlat' q hq h hqk)
    rw [hqq] at hwait
    have hlwk : cmT T q < lwT T (ks o') :=
      lt_of_lt_of_le hlw (lw_monoT h9 (by have := (hrange o').1; omega) (hG.le o'))
    have := lw_le_cm (T := T) (k := ks o') h9
    have := hwait (by omega)
    omega
  exact hG.cells hall o q hq hqk hlat hnot

end Holds

end Sol.TcAnyM.ThreadM
