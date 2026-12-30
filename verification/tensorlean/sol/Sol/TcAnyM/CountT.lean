import Sol.TcAnyM.PlacesT

/-! # Counts of the T-tile run's events, in closed form

For any test `pk` on kinds, the number of steps below `k` whose event passes `pk`: the prologue's
count, plus a whole trip's count for each finished trip, plus the count into the current trip, or,
in the tail, all `T - 3` trips, the last trip's 376 steps and the tail's count. -/

namespace Sol.TcAnyM

theorem cntInF_shift2 (f g : Nat → Bool) (a b n : Nat) (h : ∀ x, x < n → f (b + x) = g (a + x)) :
    cntInF f b n = cntInF g a n := by
  unfold cntInF
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [Function.comp]
  exact h x (List.mem_range.mp hx)

theorem cntF_eq_cntInF (f : Nat → Bool) (n : Nat) : cntF f n = cntInF f 0 n := by
  unfold cntF cntInF; rw [List.range_eq_range']

theorem cntF_congr (f g : Nat → Bool) (n : Nat) (h : ∀ x, x < n → f x = g x) : cntF f n = cntF g n := by
  rw [cntF_eq_cntInF, cntF_eq_cntInF]
  exact cntInF_shift2 f g 0 0 n (by simpa using h)

/-- The three-table shape of the event formula, with the tables and the last barrier left abstract. -/
def kdG (P R L : Nat → Option Kd) (B k : Nat) : Option Kd :=
  if k < 846 then P k else if k ≤ B then R ((k - 846) % 578) else L (k - B)

theorem kdF_eq (T k : Nat) : kdF T k = kdG (fun x => preTab.lookup x) (fun x => tripTab.lookup x) (fun x => tailTab.lookup x) (barLast T) k := rfl

/-- The closed form of a count. -/
def cntG (P R L : Nat → Option Kd) (pk : Kd → Bool) (q k : Nat) : Nat :=
  if k ≤ 846 then cntF (fun x => (P x).any pk) k
  else if k ≤ 1221 + 578 * q then
    cntF (fun x => (P x).any pk) 846 + (k - 846) / 578 * cntF (fun r => (R r).any pk) 578 +
      cntF (fun r => (R r).any pk) ((k - 846) % 578)
  else cntF (fun x => (P x).any pk) 846 + q * cntF (fun r => (R r).any pk) 578 + cntF (fun r => (R r).any pk) 376 +
    cntInF (fun t => (L t).any pk) 1 (k - (1221 + 578 * q) - 1)

theorem cntG_eq (P R L : Nat → Option Kd) (pk : Kd → Bool) {q : Nat} (hq : 1 ≤ q) (k : Nat) :
    cntF (fun k' => (kdG P R L (1221 + 578 * q) k').any pk) k = cntG P R L pk q k := by
  unfold cntG
  set B := 1221 + 578 * q with hB
  set f := fun k' => (kdG P R L B k').any pk with hf
  have hpre : ∀ x, x < 846 → f x = (P x).any pk := by
    intro x hx; simp only [hf, kdG, hx, ite_true]
  have htrip : ∀ x, 846 ≤ x → x ≤ B → f x = (R ((x - 846) % 578)).any pk := by
    intro x h1 h2; simp only [hf, kdG, show ¬ x < 846 by omega, ite_false, h2, ite_true]
  have h846 : cntF f 846 = cntF (fun x => (P x).any pk) 846 := cntF_congr _ _ _ hpre
  have hr : ∀ r, r < 578 → 846 + r ≤ B + 1 →
      cntF f (846 + r) = cntF (fun x => (P x).any pk) 846 + cntF (fun r => (R r).any pk) r := by
    intro r hr hr2
    rw [cntF_add, h846, cntF_eq_cntInF (fun r => (R r).any pk)]
    refine congrArg (cntF (fun x => (P x).any pk) 846 + ·) ?_
    apply cntInF_shift2
    intro x hx
    rw [htrip _ (by omega) (by omega), show (846 + x - 846) % 578 = 0 + x by omega]
  have hper : ∀ x, 846 ≤ x → x + 578 < B + 1 → f (x + 578) = f x := by
    intro x h1 h2
    rw [htrip _ (by omega) (by omega), htrip _ h1 (by omega), show (x + 578 - 846) % 578 = (x - 846) % 578 by omega]
  have hwhole : cntInF f 846 578 = cntF (fun r => (R r).any pk) 578 := by
    rw [cntF_eq_cntInF (fun r => (R r).any pk)]
    apply cntInF_shift2
    intro x hx
    rw [htrip _ (by omega) (by omega), show (846 + x - 846) % 578 = 0 + x by omega]
  have hmid : ∀ k, 846 ≤ k → k ≤ B → cntF f k = cntF (fun x => (P x).any pk) 846 +
      (k - 846) / 578 * cntF (fun r => (R r).any pk) 578 + cntF (fun r => (R r).any pk) ((k - 846) % 578) := by
    intro k h1 h2
    have e := cntF_period f hper ((k - 846) / 578) ((k - 846) % 578) (Nat.mod_lt _ (by omega)) (by omega)
    rw [show 846 + 578 * ((k - 846) / 578) + (k - 846) % 578 = k by omega] at e
    rw [e, hwhole, hr _ (Nat.mod_lt _ (by omega)) (by omega)]
    ring
  by_cases h1 : k ≤ 846
  · simp only [h1, ite_true]
    exact cntF_congr _ _ _ (fun x hx => hpre x (by omega))
  · simp only [h1, ite_false]
    by_cases h2 : k ≤ B
    · simp only [h2, ite_true]; exact hmid k (by omega) h2
    · simp only [h2, ite_false]
      have e1 := cntF_add f (B + 1) (k - B - 1)
      rw [show B + 1 + (k - B - 1) = k by omega] at e1
      have e2 := cntF_add f B 1
      have e3 := hmid B (by omega) le_rfl
      rw [show (B - 846) / 578 = q by omega, show (B - 846) % 578 = 375 by omega] at e3
      have e4 : cntInF f B 1 = cntInF (fun r => (R r).any pk) 375 1 := by
        apply cntInF_shift2; intro x hx
        rw [htrip _ (by omega) (by omega), show (B + x - 846) % 578 = 375 + x by omega]
      have e5 := cntF_add (fun r => (R r).any pk) 375 1
      have e6 : cntInF f (B + 1) (k - B - 1) = cntInF (fun t => (L t).any pk) 1 (k - B - 1) := by
        apply cntInF_shift2; intro x hx
        simp only [hf, kdG, show ¬ B + 1 + x < 846 by omega, show ¬ B + 1 + x ≤ B by omega, ite_false]
        rw [show B + 1 + x - B = 1 + x by omega]
      rw [e1, e2, e3, e4, e6, show (376 : Nat) = 375 + 1 from rfl, e5]
      omega

/-- The count of steps below `k` whose formula event passes `pk`. -/
def cntT (pk : Kd → Bool) (T k : Nat) : Nat := cntF (fun k' => (kdF T k').any pk) k

/-- Counts of the T-tile run, in closed form. -/
theorem cntT_eq (pk : Kd → Bool) {T : Nat} (h4 : 4 ≤ T) (k : Nat) :
    cntT pk T k = cntG (fun x => preTab.lookup x) (fun x => tripTab.lookup x) (fun x => tailTab.lookup x) pk (T - 3) k := by
  unfold cntT
  simp only [kdF_eq]
  rw [show barLast T = 1221 + 578 * (T - 3) from rfl]
  exact cntG_eq _ _ _ pk (by omega) k

end Sol.TcAnyM
