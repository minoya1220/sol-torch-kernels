import Sol.TcAnyM.FAll
import Sol.TcAnyM.KeyChk
import Sol.TcAnyM.PlaceM

/-! # The T-tile run's instruction keys

For `T = T0 + 3m` (`m ≥ 1`): at every step, the next instruction's kind, site and occurrence (where its
kind is not plain) is the formula's, `keyF T k`. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {M : Nat}

theorem fw16_spec : evWG iex (decS 16) 4134 0 cs0 fw16 s4134 = true := by
  obtain ⟨L, h, rfl⟩ := fwAll16; rwa [ck0_eq] at h

theorem fwD_spec {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) :
    evWG (iexL (stwOf T0)) (decS T0) (nOf T0) 0 s4134 (fwDOf T0) (endOf T0) = true := by
  rcases hT0 with rfl | rfl | rfl
  · obtain ⟨L, h, rfl⟩ := fwAll9; rwa [ckD9_head] at h
  · obtain ⟨L, h, rfl⟩ := fwAll10; rwa [ckD10_head] at h
  · obtain ⟨L, h, rfl⟩ := fwAll11; rwa [ckD11_head] at h

theorem mem_iff_lookupG {α : Type} [DecidableEq α] {L : List (Nat × α)} (hL : (L.map (·.1)).Nodup) (s : Nat) (x : α) :
    (s, x) ∈ L ↔ L.lookup s = some x := by
  induction L with
  | nil => simp [List.lookup]
  | cons y L ih =>
    obtain ⟨a, b⟩ := y
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hL
    obtain ⟨hn, hL⟩ := hL
    simp only [List.mem_cons, List.lookup, Prod.mk.injEq]
    by_cases hs : s = a
    · subst hs
      simp only [beq_self_eq_true, true_and, Option.some.injEq]
      constructor
      · rintro (rfl | h)
        · rfl
        · exact absurd ⟨_, h, rfl⟩ hn
      · rintro rfl; exact Or.inl rfl
    · have : (s == a) = false := by simpa using hs
      simp only [hs, false_and, false_or, this]
      exact ih hL

theorem lookup_eq_of {α : Type} [DecidableEq α] {L : List (Nat × α)} (hL : (L.map (·.1)).Nodup) {s : Nat} {o : Option α}
    (h : ∀ x, (s, x) ∈ L ↔ o = some x) : L.lookup s = o := by
  cases hl : L.lookup s with
  | none =>
    cases o with
    | none => rfl
    | some x => exact absurd ((mem_iff_lookupG hL s x).mp ((h x).mpr rfl)) (by rw [hl]; simp)
  | some x => exact ((h x).mp ((mem_iff_lookupG hL s x).mpr hl)).symm

/-- The 16-tile start's place `k` (below 4134): its key. -/
theorem rec16_key {k : Nat} (hk : k < 4134) {c : CSt} (hc : rec16 k = some c) : tcInfo c = keyF 9 k := by
  have h := evOfG_mem (e := iex) (d := decS 16) (n := 4134) (i := 0) (j := k) (a := cs0) hk hc
  rw [Nat.zero_add, (evWG_sound fw16_spec).2] at h
  have hl := lookup_eq_of fw16_nodup h
  have := List.all_eq_true.mp chkK16_ok k (List.mem_range.mpr hk)
  simp only [beq_iff_eq] at this
  rw [← hl, this]

/-- The drain's place `j`: its key. -/
theorem recD_key {T0 j : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hj : j < nOf T0) {c : CSt}
    (hc : recD T0 j = some c) : tcInfo c = keyF T0 (4134 + j) := by
  have h := evOfG_mem (e := iexL (stwOf T0)) (d := decS T0) (n := nOf T0) (i := 0) (j := j) (a := s4134) hj hc
  rw [Nat.zero_add, (evWG_sound (fwD_spec hT0)).2] at h
  have hl := lookup_eq_of (fwD_nodup hT0) h
  have := List.all_eq_true.mp (chkKD_ok hT0) j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at this
  rw [← hl, this]

/-- Past step 2400, a key of occurrence 0 is at a site with no counter. -/
theorem keyF_zero {T k : Nat} (h9 : 9 ≤ T) (hk : 2400 ≤ k) {kd : Kd} {s : Nat}
    (h : keyF T k = some (kd, s, some 0)) : Sol.TcKS.GemmRunG.TL.K s = none := by
  by_cases h2 : k ≤ barLast T
  · rw [keyF_trip (by omega) h2] at h
    cases hx : tripK.lookup ((k - 846) % 578) with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      omega
  · rw [keyF_tail (by omega)] at h
    cases hx : tailK.lookup (k - barLast T) with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      have hm := List.all_eq_true.mp tailK_ok _ (lookup_mem_tail hx)
      obtain ⟨kd', s', d⟩ := x
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, h0⟩ := h
      cases d with
      | none => simpa using hm
      | some d => simp only [tOcc] at h0; simp only [decide_eq_true_eq] at hm; omega

theorem tcInfo_none_crel {R : PureRegs → PureRegs → Prop} {a b : CSt} (h : CRel R a b) (hx : tcInfo a = none) :
    tcInfo b = none := by
  obtain ⟨h1, h2, -⟩ := h
  unfold tcInfo at hx ⊢
  rw [← h1, ← h2]
  split at hx
  · rename_i hex; simp [hex]
  · rename_i hex
    simp only [hex, Bool.false_eq_true, ite_false]
    split at hx
    · split at hx
      · split_ifs at hx with hk
        simp [hk]
      · rfl
    · rfl

/-- A recorded key past step 2400, `i` trips on under the trip relation. -/
theorem key_crel {i T' s : Nat} {a b : CSt} (h : CRel (TripRel i) a b) (h9 : 9 ≤ T') (hs : 2400 ≤ s)
    (ha : tcInfo a = keyF T' s) : tcInfo b = (keyF T' s).map (occSh i) := by
  cases hk : keyF T' s with
  | none => rw [hk] at ha; exact tcInfo_none_crel h ha
  | some x =>
    obtain ⟨kd, st, o⟩ := x
    have hso : ∃ n, o = some n := by
      by_cases h2 : s ≤ barLast T'
      · rw [keyF_trip (by omega) h2] at hk
        cases hx : tripK.lookup ((s - 846) % 578) <;> rw [hx] at hk <;> simp at hk
        exact ⟨_, hk.2.2.symm⟩
      · rw [keyF_tail (by omega)] at hk
        cases hx : tailK.lookup (s - barLast T') <;> rw [hx] at hk <;> simp at hk
        exact ⟨_, hk.2.2.symm⟩
    obtain ⟨n, rfl⟩ := hso
    rw [hk] at ha
    exact tcInfo_crel h ha (fun h0 => keyF_zero h9 hs (h0 ▸ hk))

theorem keyF_pre {T k : Nat} (h9 : 9 ≤ T) (hk : k < 4134) : keyF T k = keyF 9 k := by
  by_cases h1 : k < 846
  · rw [keyF_lt h1, keyF_lt h1]
  · rw [keyF_trip (by omega) (by unfold barLast; omega), keyF_trip (by omega) (by unfold barLast; omega)]

/-- Every step of the T-tile run: the next instruction's key is the formula's. -/
theorem keyF_at {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hk : k < endT T) :
    ∃ c, runT M T T0 m k = some c ∧ tcInfo c = keyF T k := by
  have hn := nOf_eq hT0
  have hk' : k < 4134 + 1734 * m + nOf T0 := by
    unfold endT barLast at hk; rw [hn]; unfold bOff; rcases hT0 with rfl | rfl | rfl <;> omega
  by_cases h1 : k < 4134
  · obtain ⟨c, hc1, hc2⟩ := place_pre (M := M) (T0 := T0) (m := m) (T := T) (by omega) (by omega) h1.le
    exact ⟨c, hc2, by rw [rec16_key h1 hc1, keyF_pre (T := T) (by omega) h1]⟩
  · by_cases h2 : k < 4134 + 1734 * m
    · have hi1 : 1 ≤ (k - 2400) / 1734 := by omega
      have hi : (k - 2400) / 1734 ≤ m := by omega
      obtain ⟨c, c', hc1, hc2, hr⟩ := place_steady (M := M) hM hT0 hT h4 hi1 hi (j := (k - 2400) % 1734) (by omega)
      have hkk : 2400 + 1734 * ((k - 2400) / 1734) + (k - 2400) % 1734 = k := by omega
      rw [hkk] at hc2
      refine ⟨c', hc2, ?_⟩
      rw [key_crel hr (le_refl 9) (by omega) (rec16_key (by omega) hc1)]
      have hb : barLast T = 4134 + 1734 * m + bOff T0 := by
        unfold barLast bOff; rcases hT0 with rfl | rfl | rfl <;> omega
      have := keyF_steady (T := T) (T' := 9) (i := (k - 2400) / 1734) (s := 2400 + (k - 2400) % 1734)
        (by omega) (by unfold barLast; omega) (by omega)
      rw [show 2400 + (k - 2400) % 1734 + 1734 * ((k - 2400) / 1734) = k by omega] at this
      exact this.symm
    · obtain ⟨c, c', hc1, hc2, hr⟩ := place_drain (M := M) hM hT0 hm hT h4 (j := k - 4134 - 1734 * m) (by omega)
      rw [show 4134 + 1734 * m + (k - 4134 - 1734 * m) = k by omega] at hc2
      refine ⟨c', hc2, ?_⟩
      have h9 : 9 ≤ T0 := by rcases hT0 with rfl | rfl | rfl <;> omega
      rw [key_crel hr h9 (by omega) (recD_key hT0 (by omega) hc1), ← keyF_drain hT0 hT,
        show 4134 + 1734 * m + (k - 4134 - 1734 * m) = k by omega]

end Sol.TcAnyM
