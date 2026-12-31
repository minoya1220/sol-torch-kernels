import Sol.TcAnyM.EventAll
import Sol.TcAnyM.PlaceM
import Sol.TcAnyM.KindM

/-! # The T-tile run's events

For `T = T0 + 3m` (`m ≥ 1`), the event at step `k` of the T-tile run (a barrier, copy, commit, wait,
store or load, with its kind) is the recorded one at the matching place: the 16-tile start's below
step 2400, its trips 2 to 4 repeated every 1734 steps up to the drain, then the `T0` drain's. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {M : Nat}

theorem ev16_spec : evW iex (decS 16) 4134 0 cs0 ev16 s4134 = true := by
  obtain ⟨L, h, rfl⟩ := evAll16; rwa [ck0_eq] at h

theorem evD_spec {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) :
    evW (iexL (stwOf T0)) (decS T0) (nOf T0) 0 s4134 (evDOf T0) (endOf T0) = true := by
  rcases hT0 with rfl | rfl | rfl
  · obtain ⟨L, h, rfl⟩ := evAll9; rwa [ckD9_head] at h
  · obtain ⟨L, h, rfl⟩ := evAll10; rwa [ckD10_head] at h
  · obtain ⟨L, h, rfl⟩ := evAll11; rwa [ckD11_head] at h

/-- The 16-tile start's place `k` (below 4134): its event. -/
theorem rec16_event {k : Nat} (hk : k < 4134) {c : CSt} (hc : rec16 k = some c) (kd : Kd) :
    (k, kd) ∈ ev16 ↔ notable (headKd c) = true ∧ kd = headKd c := by
  have h := evOf_mem (e := iex) (d := decS 16) (n := 4134) (i := 0) (j := k) (a := cs0) hk hc kd
  rw [Nat.zero_add, (evW_sound ev16_spec).2] at h
  exact h

/-- The drain's place `j`: its event. -/
theorem recD_event {T0 j : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hj : j < nOf T0) {c : CSt}
    (hc : recD T0 j = some c) (kd : Kd) :
    (j, kd) ∈ evDOf T0 ↔ notable (headKd c) = true ∧ kd = headKd c := by
  have h := evOf_mem (e := iexL (stwOf T0)) (d := decS T0) (n := nOf T0) (i := 0) (j := j) (a := s4134) hj hc kd
  rw [Nat.zero_add, (evW_sound (evD_spec hT0)).2] at h
  exact h

/-- The recorded place step `k` of the T-tile run stands for: in the 16-tile start (`true`) or the drain. -/
def srcOf (m k : Nat) : Bool × Nat :=
  if k < 4134 then (true, k)
  else if k < 4134 + 1734 * m then (true, 2400 + (k - 2400) % 1734)
  else (false, k - 4134 - 1734 * m)

/-- The event list a place's source is in. -/
def evSrc (T0 : Nat) (b : Bool) : List (Nat × Kd) := if b then ev16 else evDOf T0

/-- Every step of the T-tile run: its kind is notable exactly where the recorded event list says. -/
theorem eventT {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hk : k < 4134 + 1734 * m + nOf T0) :
    ∃ c, runT M T T0 m k = some c ∧ ∀ kd,
      ((srcOf m k).2, kd) ∈ evSrc T0 (srcOf m k).1 ↔ notable (headKd c) = true ∧ kd = headKd c := by
  unfold srcOf evSrc
  by_cases h1 : k < 4134
  · simp only [h1, ite_true]
    obtain ⟨c, hc1, hc2⟩ := place_pre (M := M) (T0 := T0) (m := m) (T := T) (by omega) (by omega) h1.le
    exact ⟨c, hc2, rec16_event h1 hc1⟩
  · simp only [h1, ite_false]
    by_cases h2 : k < 4134 + 1734 * m
    · simp only [h2, ite_true]
      have hi1 : 1 ≤ (k - 2400) / 1734 := by omega
      have hi : (k - 2400) / 1734 ≤ m := by omega
      obtain ⟨c, c', hc1, hc2, hr⟩ := place_steady (M := M) hM hT0 hT h4 hi1 hi (j := (k - 2400) % 1734) (by omega)
      rw [show 2400 + 1734 * ((k - 2400) / 1734) + (k - 2400) % 1734 = k by omega] at hc2
      refine ⟨c', hc2, fun kd => ?_⟩
      rw [rec16_event (by omega) hc1 kd, headKd_crel hr]
    · simp only [h2, ite_false]
      obtain ⟨c, c', hc1, hc2, hr⟩ := place_drain (M := M) hM hT0 hm hT h4 (j := k - 4134 - 1734 * m) (by omega)
      rw [show 4134 + 1734 * m + (k - 4134 - 1734 * m) = k by omega] at hc2
      refine ⟨c', hc2, fun kd => ?_⟩
      show (_, kd) ∈ evDOf T0 ↔ _
      rw [recD_event hT0 (by omega) hc1 kd, headKd_crel hr]

end Sol.TcAnyM
