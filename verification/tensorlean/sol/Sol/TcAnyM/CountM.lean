import Sol.TcAnyM.EventT

/-! # Counting the T-tile run's events

`evAt T0 m k` is the event at step `k` of the `T0 + 3m` tile run (`none` where nothing notable runs),
read off the recorded lists. From step 2400 to the drain it repeats every 1734 steps, so counts of
barriers, commits and the like before step `k` are a start count, a count per stretch times the
stretches, and a drain count. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The event at step `k`. -/
def evAt (T0 m k : Nat) : Option Kd := (evSrc T0 (srcOf m k).1).lookup (srcOf m k).2

/-- In the repeated stretches the events repeat every 1734 steps. -/
theorem evAt_period {T0 m k : Nat} (h1 : 2400 ≤ k) (h2 : k + 1734 < 4134 + 1734 * m) :
    evAt T0 m (k + 1734) = evAt T0 m k := by
  unfold evAt srcOf
  by_cases h3 : k < 4134
  · simp only [h3, ite_true, show ¬ k + 1734 < 4134 by omega, ite_false, show k + 1734 < 4134 + 1734 * m by omega]
    rw [show 2400 + (k + 1734 - 2400) % 1734 = k by omega]
  · simp only [h3, ite_false, show ¬ k + 1734 < 4134 by omega, show k + 1734 < 4134 + 1734 * m by omega,
      show k < 4134 + 1734 * m by omega, ite_true]
    rw [show (k + 1734 - 2400) % 1734 = (k - 2400) % 1734 by omega]

/-- The number of steps below `k` where `f` holds. -/
def cntF (f : Nat → Bool) (k : Nat) : Nat := ((List.range k).filter f).length

/-- The count over `[a, a + n)`. -/
def cntInF (f : Nat → Bool) (a n : Nat) : Nat := ((List.range' a n).filter f).length

theorem cntF_add (f : Nat → Bool) (a n : Nat) : cntF f (a + n) = cntF f a + cntInF f a n := by
  unfold cntF cntInF
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1, List.filter_append, List.length_append]
  simp only [Nat.zero_add]

theorem cntInF_shift (f : Nat → Bool) (a b n : Nat) (h : ∀ x, x < n → f (b + x) = f (a + x)) :
    cntInF f b n = cntInF f a n := by
  unfold cntInF
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [Function.comp]
  exact h x (List.mem_range.mp hx)

/-- A function periodic with period `p` on `[a, e)`: counts from `a` are a start count plus whole periods. -/
theorem cntF_period (f : Nat → Bool) {a p e : Nat}
    (hper : ∀ x, a ≤ x → x + p < e → f (x + p) = f x) :
    ∀ q r, r < p → a + p * q + r < e → cntF f (a + p * q + r) = cntF f (a + r) + q * cntInF f a p := by
  intro q
  induction q with
  | zero => intro r _ _; simp
  | succ q ih =>
    intro r hr hq
    have hw : ∀ y, y + p + p ≤ e → a ≤ y → cntInF f (y + p) p = cntInF f y p := by
      intro y hy ha
      apply cntInF_shift
      intro x hx
      rw [show y + p + x = (y + x) + p by omega, hper _ (by omega) (by omega)]
    -- windows of length p starting anywhere in [a, e - p] count the same
    have hall : ∀ j s, s < p → a + p * j + s + p ≤ e → cntInF f (a + p * j + s) p = cntInF f a p := by
      intro j
      induction j with
      | zero =>
        intro s hs he
        simp only [Nat.mul_zero, Nat.add_zero]
        have e1 := cntF_add f (a + s) p
        have e2 := cntF_add f a s
        have e3 := cntF_add f a p
        have e4 := cntF_add f (a + p) s
        have e5 : cntInF f (a + p) s = cntInF f a s := by
          apply cntInF_shift; intro x hx
          rw [show a + p + x = (a + x) + p by omega, hper _ (by omega) (by omega)]
        rw [show a + s + p = a + p + s by omega] at e1
        rw [e2] at e1; rw [e4, e3, e5] at e1
        omega
      | succ j ihj =>
        intro s hs he
        have he' : a + p * j + s + p + p ≤ e := by rw [Nat.mul_succ] at he; omega
        rw [show a + p * (j + 1) + s = (a + p * j + s) + p by ring, hw _ he' (by omega),
          ihj s hs (by omega)]
    have hq' : a + p * q + r + p < e := by rw [Nat.mul_succ] at hq; omega
    rw [show a + p * (q + 1) + r = (a + p * q + r) + p by ring, cntF_add, ih r hr (by omega),
      hall q r hr (by omega)]
    ring

/-- The number of steps below `k` whose event satisfies `p`. -/
def cnt (p : Kd → Bool) (T0 m k : Nat) : Nat := cntF (fun k' => (evAt T0 m k').any p) k

/-- Counts in the stretches: the count below step `2400 + r` plus `q` stretch counts. -/
theorem cnt_stretch (p : Kd → Bool) {T0 m q r : Nat} (hr : r < 1734) (hq : 2400 + 1734 * q + r < 4134 + 1734 * m) :
    cnt p T0 m (2400 + 1734 * q + r) = cnt p T0 m (2400 + r) + q * cntInF (fun k' => (evAt T0 m k').any p) 2400 1734 :=
  cntF_period _ (e := 4134 + 1734 * m) (fun x h1 h2 => by simp only [evAt_period h1 h2]) q r hr hq

end Sol.TcAnyM
