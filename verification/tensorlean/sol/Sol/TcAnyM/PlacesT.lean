import Sol.TcAnyM.CountM

/-! # The T-tile run's events as formulas in T

For `T = T0 + 3m` tiles (`K = 64 T`), every notable event of the run is given by three tables: the
prologue's (steps below 846), one trip's (each trip of 578 steps from step 846, for trips 0 to `T - 3`),
and the tail's (after the last trip's barrier at `barLast T = 1221 + 578 (T - 3)`), with the run's
end at `barLast T + 1477`. At `T = 8` these are the K = 512 proof's literal lists. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The prologue's events (steps below 846). -/
def preTab : List (Nat × Kd) :=
  [(230, .stvsh), (234, .stvsh), (238, .stvsh), (242, .stvsh), (246, .stvsh), (250, .stvsh), (254, .stvsh),
   (258, .stvsh), (260, .stvsh), (262, .stvsh), (264, .stvsh), (266, .stvsh), (274, .stvsh), (278, .stvsh),
   (282, .stvsh), (286, .stvsh), (290, .stvsh), (294, .stvsh), (298, .stvsh), (302, .stvsh), (304, .stvsh),
   (306, .stvsh), (308, .stvsh), (310, .stvsh), (312, .bar), (351, .cpa), (355, .cpa), (359, .cpa),
   (363, .cpa), (367, .cpa), (371, .cpa), (375, .cpa), (378, .cpa), (381, .commit), (481, .cpa),
   (485, .cpa), (489, .cpa), (493, .cpa), (497, .cpa), (501, .cpa), (505, .cpa), (509, .cpa),
   (511, .commit), (549, .wait 1), (551, .bar)]

/-- One trip's events, by the step's place in the trip. -/
def tripTab : List (Nat × Kd) :=
  [(0, .cpa), (4, .cpa), (8, .cpa), (12, .cpa), (18, .cpa), (22, .cpa), (26, .cpa), (29, .cpa),
   (31, .commit), (373, .wait 1), (375, .bar)]

/-- The tail's events, by the step's distance past the last trip's barrier. -/
def tailTab : List (Nat × Kd) :=
  [(176, .commit), (518, .wait 1), (520, .bar), (696, .commit), (1038, .wait 1), (1040, .bar),
   (1211, .wait 0), (1213, .bar), (1241, .stsh), (1243, .stsh), (1245, .stsh), (1247, .stsh),
   (1249, .stsh), (1251, .stsh), (1253, .stsh), (1255, .stsh), (1257, .stsh), (1259, .stsh), (1261, .stsh),
   (1263, .stsh), (1265, .stsh), (1267, .stsh), (1269, .stsh), (1271, .stsh), (1273, .bar), (1317, .ldvsh),
   (1319, .ldvsh), (1321, .ldvsh), (1323, .ldvsh), (1325, .ldvsh), (1327, .ldvsh), (1329, .ldvsh),
   (1331, .ldvsh), (1409, .stvg), (1432, .stvg), (1455, .stvg), (1475, .stvg)]

/-- The last trip's barrier. -/
def barLast (T : Nat) : Nat := 1221 + 578 * (T - 3)

/-- The run's length. -/
def endT (T : Nat) : Nat := barLast T + 1477

/-- The event at step `k` of the T-tile run. -/
def kdF (T k : Nat) : Option Kd :=
  if k < 846 then preTab.lookup k
  else if k ≤ barLast T then tripTab.lookup ((k - 846) % 578)
  else tailTab.lookup (k - barLast T)

/-! ## Checking the tables against the recorded runs -/

def chk16 : Bool := (List.range 4134).all fun k =>
  ev16.lookup k == (if k < 846 then preTab.lookup k else tripTab.lookup ((k - 846) % 578))

theorem chk16_ok : chk16 = true := by decide +kernel

/-- The last trip's barrier's place in the drain. -/
def bOff (T0 : Nat) : Nat := 555 + 578 * (T0 - 9)

def chkD (T0 : Nat) : Bool := (List.range (nOf T0)).all fun j =>
  (evDOf T0).lookup j == (if j ≤ bOff T0 then tripTab.lookup ((j + 398) % 578) else tailTab.lookup (j - bOff T0))

theorem chkD9_ok : chkD 9 = true := by decide +kernel
theorem chkD10_ok : chkD 10 = true := by decide +kernel
theorem chkD11_ok : chkD 11 = true := by decide +kernel

theorem chkD_ok {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : chkD T0 = true := by
  rcases h with rfl | rfl | rfl
  · exact chkD9_ok
  · exact chkD10_ok
  · exact chkD11_ok

theorem nOf_eq {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : nOf T0 = bOff T0 + 1477 := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- Every step of the T-tile run: its event is the formula's. -/
theorem evAt_kdF {T T0 m k : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (hk : k < endT T) : evAt T0 m k = kdF T k := by
  have hb : barLast T = 4134 + 1734 * m + bOff T0 := by
    unfold barLast bOff; rcases hT0 with rfl | rfl | rfl <;> omega
  have hn := nOf_eq hT0
  unfold evAt srcOf evSrc
  by_cases h1 : k < 4134 + 1734 * m
  · have hs : ∀ s, s < 4134 → ev16.lookup s =
        (if s < 846 then preTab.lookup s else tripTab.lookup ((s - 846) % 578)) := by
      intro s hs
      have := List.all_eq_true.mp chk16_ok s (List.mem_range.mpr hs)
      simpa using this
    have hkF : kdF T k = (if k < 846 then preTab.lookup k else tripTab.lookup ((k - 846) % 578)) := by
      unfold kdF
      by_cases h3 : k < 846
      · simp [h3]
      · simp only [h3, ite_false, show k ≤ barLast T by omega, ite_true]
    rw [hkF]
    by_cases h2 : k < 4134
    · simp only [h2, ite_true]; exact hs k h2
    · simp only [h2, ite_false, h1, ite_true]
      rw [hs _ (by omega)]
      simp only [show ¬ (2400 + (k - 2400) % 1734 < 846) by omega, ite_false, show ¬ k < 846 by omega]
      rw [show (2400 + (k - 2400) % 1734 - 846) % 578 = (k - 846) % 578 by omega]
  · simp only [show ¬ k < 4134 by omega, h1, ite_false]
    have hj : k - 4134 - 1734 * m < nOf T0 := by unfold endT at hk; omega
    have := List.all_eq_true.mp (chkD_ok hT0) _ (List.mem_range.mpr hj)
    simp only [beq_iff_eq] at this
    show (evDOf T0).lookup _ = _
    rw [this]
    unfold kdF
    simp only [show ¬ k < 846 by omega, ite_false]
    by_cases h3 : k ≤ barLast T
    · simp only [h3, ite_true, show k - 4134 - 1734 * m ≤ bOff T0 by omega]
      rw [show (k - 4134 - 1734 * m + 398) % 578 = (k - 846) % 578 by omega]
    · simp only [h3, ite_false, show ¬ (k - 4134 - 1734 * m ≤ bOff T0) by omega]
      rw [show k - 4134 - 1734 * m - bOff T0 = k - barLast T by omega]

/-! ## The formula at each step's state -/

theorem mem_iff_lookup {L : List (Nat × Kd)} (hL : (L.map (·.1)).Nodup) (s : Nat) (kd : Kd) :
    (s, kd) ∈ L ↔ L.lookup s = some kd := by
  induction L with
  | nil => simp [List.lookup]
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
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

theorem ev16_nodup : (ev16.map (·.1)).Nodup := by decide +kernel
theorem evD_nodup {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : ((evDOf T0).map (·.1)).Nodup := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Every step of the T-tile run: its head is a notable kind `kd` exactly where the formula says. -/
theorem kdF_at {M T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hk : k < endT T) :
    ∃ c, runT M T T0 m k = some c ∧ ∀ kd, kdF T k = some kd ↔ notable (headKd c) = true ∧ kd = headKd c := by
  have hn := nOf_eq hT0
  have hk' : k < 4134 + 1734 * m + nOf T0 := by
    unfold endT barLast at hk; rw [hn]; unfold bOff; rcases hT0 with rfl | rfl | rfl <;> omega
  obtain ⟨c, hc, h⟩ := eventT (M := M) hM hT0 hm hT h4 hk'
  refine ⟨c, hc, fun kd => ?_⟩
  rw [← h kd, ← evAt_kdF hT0 hm hT hk]
  unfold evAt
  have hnd : ((evSrc T0 (srcOf m k).1).map (·.1)).Nodup := by
    unfold evSrc; split
    · exact ev16_nodup
    · exact evD_nodup hT0
  exact (mem_iff_lookup hnd _ kd).symm

end Sol.TcAnyM
