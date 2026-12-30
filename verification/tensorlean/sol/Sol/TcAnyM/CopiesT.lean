import Sol.TcAnyM.PlacesK

/-! # The T-tile run's copies

The run issues `8 T` copies, eight for each tile. Copy `c` is chunk `c % 8` of tile `c / 8`; tiles 0
and 1 are copied in the prologue, tile `t ≥ 2` in trip `t - 2`. Its chunk key, the shared-memory
stage and chunk it fills, is `(c / 8 % 3, c % 8)`, as at K = 512. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyM

def pre_cp : List Nat := [351, 355, 359, 363, 367, 371, 375, 378, 481, 485, 489, 493, 497, 501, 505, 509]
def trip_cp : List Nat := [0, 4, 8, 12, 18, 22, 26, 29]

/-- The place of copy `c`. -/
def pos_cp (c : Nat) : Nat :=
  if c < 16 then pre_cp.getD c 0 else 846 + 578 * ((c - 16) / 8) + trip_cp.getD ((c - 16) % 8) 0

/-- The number of copies. -/
def n_cp (T : Nat) : Nat := 8 * T

/-- Copy `c`'s chunk key. -/
def keyCp (c : Nat) : Nat × Nat := (c / 8 % 3, c % 8)

def preOK_cp : Bool := (List.range 846).all fun k => (preTab.lookup k).any (· == .cpa) == pre_cp.contains k
theorem preOK_cp_ok : preOK_cp = true := by decide +kernel
def tripOK_cp : Bool := (List.range 578).all fun r => (tripTab.lookup r).any (· == .cpa) == trip_cp.contains r
theorem tripOK_cp_ok : tripOK_cp = true := by decide +kernel
def tailOK_cp : Bool := (List.range 1477).all fun t => (tailTab.lookup t).any (· == .cpa) == false
theorem tailOK_cp_ok : tailOK_cp = true := by decide +kernel

def preIdxOK : Bool := (List.range 846).all fun k => !(pre_cp.contains k) ||
  (pre_cp.idxOf k < 16 && pre_cp.getD (pre_cp.idxOf k) 0 == k)
theorem preIdxOK_ok : preIdxOK = true := by decide +kernel
def tripIdxOK : Bool := (List.range 578).all fun r => !(trip_cp.contains r) ||
  (trip_cp.idxOf r < 8 && trip_cp.getD (trip_cp.idxOf r) 0 == r)
theorem tripIdxOK_ok : tripIdxOK = true := by decide +kernel
def preGetOK : Bool := (List.range 16).all fun c => pre_cp.contains (pre_cp.getD c 0) && pre_cp.getD c 0 < 846
theorem preGetOK_ok : preGetOK = true := by decide +kernel
def tripGetOK : Bool := (List.range 8).all fun j => trip_cp.contains (trip_cp.getD j 0) && trip_cp.getD j 0 < 30
theorem tripGetOK_ok : tripGetOK = true := by decide +kernel
def preIncOK : Bool := (List.range 15).all fun c => pre_cp.getD c 0 < pre_cp.getD (c + 1) 0
theorem preIncOK_ok : preIncOK = true := by decide +kernel
def tripIncOK : Bool := (List.range 7).all fun j => trip_cp.getD j 0 < trip_cp.getD (j + 1) 0
theorem tripIncOK_ok : tripIncOK = true := by decide +kernel

theorem all_at {f : Nat → Bool} {n : Nat} (h : (List.range n).all f = true) {x : Nat} (hx : x < n) : f x = true :=
  List.all_eq_true.mp h x (List.mem_range.mpr hx)

theorem pre_get {c : Nat} (hc : c < 16) : pre_cp.contains (pre_cp.getD c 0) = true ∧ pre_cp.getD c 0 < 846 := by
  have := all_at preGetOK_ok hc; simpa using this

theorem trip_get {j : Nat} (hj : j < 8) : trip_cp.contains (trip_cp.getD j 0) = true ∧ trip_cp.getD j 0 < 30 := by
  have := all_at tripGetOK_ok hj; simpa using this

theorem kdF_cp {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) :
    (kdF T k).any (· == .cpa) = true ↔ ∃ c, c < n_cp T ∧ pos_cp c = k := by
  have hb : 846 + 375 + 578 * (T - 3) = barLast T := by unfold barLast; omega
  unfold endT at hk
  unfold kdF
  by_cases h1 : k < 846
  · have := all_at preOK_cp_ok h1
    simp only [h1, ite_true]
    rw [show (List.lookup k preTab).any (· == .cpa) = pre_cp.contains k from by simpa using this]
    constructor
    · intro h
      have := all_at preIdxOK_ok h1
      simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact ⟨pre_cp.idxOf k, by unfold n_cp; omega, by unfold pos_cp; rw [if_pos this.1]; exact this.2⟩
    · rintro ⟨c, hc, rfl⟩
      unfold pos_cp at h1 ⊢
      split_ifs at h1 ⊢ with h
      · exact (pre_get h).1
      · have := trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega)); omega
  · simp only [h1, ite_false]
    by_cases h2 : k ≤ barLast T
    · have := all_at tripOK_cp_ok (x := (k - 846) % 578) (Nat.mod_lt _ (by omega))
      simp only [h2, ite_true]
      rw [show (List.lookup ((k - 846) % 578) tripTab).any (· == .cpa) = trip_cp.contains ((k - 846) % 578) from by
        simpa using this]
      constructor
      · intro h
        have := all_at tripIdxOK_ok (x := (k - 846) % 578) (Nat.mod_lt _ (by omega))
        simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        have hr : (k - 846) % 578 < 30 := by have := (trip_get this.1).2; omega
        refine ⟨16 + 8 * ((k - 846) / 578) + trip_cp.idxOf ((k - 846) % 578), ?_, ?_⟩
        · unfold n_cp; unfold barLast at h2; omega
        · unfold pos_cp
          rw [if_neg (by omega), show (16 + 8 * ((k - 846) / 578) + trip_cp.idxOf ((k - 846) % 578) - 16) / 8 =
            (k - 846) / 578 by omega, show (16 + 8 * ((k - 846) / 578) + trip_cp.idxOf ((k - 846) % 578) - 16) % 8 =
            trip_cp.idxOf ((k - 846) % 578) by omega, this.2]
          omega
      · rintro ⟨c, hc, rfl⟩
        unfold pos_cp at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ with h
        · exact absurd (pre_get h).2 (by omega)
        · have hj := trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))
          rw [show (846 + 578 * ((c - 16) / 8) + trip_cp.getD ((c - 16) % 8) 0 - 846) % 578 =
            trip_cp.getD ((c - 16) % 8) 0 by omega]
          exact hj.1
    · have := all_at tailOK_cp_ok (x := k - barLast T) (by omega)
      simp only [h2, ite_false]
      rw [show (List.lookup (k - barLast T) tailTab).any (· == .cpa) = false from by simpa using this]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro c hc he
      unfold pos_cp at he
      unfold n_cp at hc
      split_ifs at he with h
      · have := (pre_get h).2; omega
      · have := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2
        unfold barLast at h2; omega

theorem pos_cp_succ {c : Nat} : pos_cp c < pos_cp (c + 1) := by
  unfold pos_cp
  by_cases h : c + 1 < 16
  · rw [if_pos (by omega), if_pos h]
    have := all_at preIncOK_ok (x := c) (by omega)
    simpa using this
  · by_cases h' : c = 15
    · subst h'; decide
    · rw [if_neg (by omega), if_neg h]
      by_cases hj : (c - 16) % 8 = 7
      · have e1 : (c + 1 - 16) / 8 = (c - 16) / 8 + 1 := by omega
        have e2 : (c + 1 - 16) % 8 = 0 := by omega
        rw [e1, e2]
        have := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2
        have := (trip_get (j := 0) (by omega)).2
        omega
      · have e1 : (c + 1 - 16) / 8 = (c - 16) / 8 := by omega
        have e2 : (c + 1 - 16) % 8 = (c - 16) % 8 + 1 := by omega
        rw [e1, e2]
        have := all_at tripIncOK_ok (x := (c - 16) % 8) (by omega)
        simp only [decide_eq_true_eq] at this
        omega

theorem pos_cp_lt {c d : Nat} (h : c < d) : pos_cp c < pos_cp d := by
  induction d with
  | zero => omega
  | succ d ih =>
    have := pos_cp_succ (c := d)
    rcases Nat.lt_or_ge c d with h' | h'
    · have := ih h'; omega
    · obtain rfl : c = d := by omega
      exact this

theorem pos_cp_end {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) : pos_cp c < endT T := by
  unfold pos_cp endT barLast; unfold n_cp at hc
  split_ifs with h
  · have := (pre_get h).2; omega
  · have := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2; omega

/-- Copies before copy `c`'s place: `c`. -/
theorem cnt_cp {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) : cntT (· == .cpa) T (pos_cp c) = c :=
  cntT_pos (E := endT T) (fun _ _ h1 _ => pos_cp_lt h1) (fun _ h => pos_cp_end h9 h)
    (fun _ hk => kdF_cp h9 hk) c hc

theorem cnt_cp_succ {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) : cntT (· == .cpa) T (pos_cp c + 1) = c + 1 :=
  cntT_pos_succ (E := endT T) (fun _ _ h1 _ => pos_cp_lt h1) (fun _ h => pos_cp_end h9 h)
    (fun _ hk => kdF_cp h9 hk) c hc

end Sol.TcAnyM.ThreadM
