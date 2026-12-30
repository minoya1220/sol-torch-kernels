import Sol.TcAnyM.CopiesT

/-! # Counts at each place of the T-tile run, for the CTA invariant

The K = 512 invariant's counts (`ph`, `cm`, `lw`) for T tiles, and the facts its thread step needs:
how each changes over one place, and the commits and waits at each copy. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAnyM

/-- Between consecutive places of a kind the count is fixed. -/
theorem cntT_between {pk : Kd → Bool} {T n E : Nat} {pos : Nat → Nat}
    (hlt : ∀ p q, p < q → q < n → pos p < pos q) (hE : ∀ p, p < n → pos p < E)
    (hiff : ∀ k, k < E → ((kdF T k).any pk = true ↔ ∃ p, p < n ∧ pos p = k))
    {p k : Nat} (hp : p + 1 < n) (h1 : pos p < k) (h2 : k ≤ pos (p + 1)) : cntT pk T k = p + 1 := by
  rw [cntT_gap (a := pos p + 1) (by omega), cntT_pos_succ hlt hE hiff p (by omega)]
  intro x hx1 hx2
  cases h : (kdF T x).any pk
  · rfl
  · obtain ⟨q, hq, rfl⟩ := (hiff x (by have := hE (p + 1) hp; omega)).mp h
    rcases Nat.lt_trichotomy q p with h' | h' | h'
    · have := hlt q p h' (by omega); omega
    · subst h'; omega
    · rcases Nat.lt_trichotomy q (p + 1) with h'' | h'' | h''
      · omega
      · subst h''; omega
      · have := hlt (p + 1) q h'' hq; omega

theorem cntT_before {pk : Kd → Bool} {T n E : Nat} {pos : Nat → Nat}
    (hlt : ∀ p q, p < q → q < n → pos p < pos q) (hE : ∀ p, p < n → pos p < E)
    (hiff : ∀ k, k < E → ((kdF T k).any pk = true ↔ ∃ p, p < n ∧ pos p = k))
    (hn : 0 < n) {k : Nat} (hk : k ≤ pos 0) : cntT pk T k = 0 := by
  have := cntT_pos hlt hE hiff 0 hn
  rw [← this]
  symm
  apply cntT_gap hk
  intro x hx1 hx2
  cases h : (kdF T x).any pk
  · rfl
  · obtain ⟨q, hq, rfl⟩ := (hiff x (by have := hE 0 hn; omega)).mp h
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · omega
    · have := hlt 0 q hq0 hq; omega

/-- Commits before place `k`. -/
def cmT (T k : Nat) : Nat := cntT (· == .commit) T k
/-- Barriers before place `k`: the phase. -/
def phT (T k : Nat) : Nat := cntT (· == .bar) T k
/-- Waits before place `k`. -/
def nwT (T k : Nat) : Nat := cntT isWaitK T k

/-- The depth of wait `p`: one, but none for the last. -/
def depWt (T p : Nat) : Nat := if p + 1 = n_wt T then 0 else 1

/-- After the last wait before `k`, the copy groups below this are done. -/
def lwT (T k : Nat) : Nat := if nwT T k = 0 then 0 else cmT T (pos_wt T (nwT T k - 1)) - depWt T (nwT T k - 1)

theorem cm_between {T p k : Nat} (h9 : 9 ≤ T) (hp : p + 1 < n_cm T) (h1 : pos_cm T p < k)
    (h2 : k ≤ pos_cm T (p + 1)) : cmT T k = p + 1 :=
  cntT_between (E := endT T) (fun _ _ a b => pos_cm_lt h9 a b) (fun _ h => pos_cm_end h9 h)
    (fun _ hk => kdF_cm h9 hk) hp h1 h2

theorem cm_before {T k : Nat} (h9 : 9 ≤ T) (hk : k ≤ pos_cm T 0) : cmT T k = 0 :=
  cntT_before (E := endT T) (fun _ _ a b => pos_cm_lt h9 a b) (fun _ h => pos_cm_end h9 h)
    (fun _ hk => kdF_cm h9 hk) (by unfold n_cm; omega) hk

theorem nw_between {T p k : Nat} (h9 : 9 ≤ T) (hp : p + 1 < n_wt T) (h1 : pos_wt T p < k)
    (h2 : k ≤ pos_wt T (p + 1)) : nwT T k = p + 1 :=
  cntT_between (E := endT T) (fun _ _ a b => pos_wt_lt h9 a b) (fun _ h => pos_wt_end h9 h)
    (fun _ hk => kdF_wt h9 hk) hp h1 h2

theorem nw_before {T k : Nat} (h9 : 9 ≤ T) (hk : k ≤ pos_wt T 0) : nwT T k = 0 :=
  cntT_before (E := endT T) (fun _ _ a b => pos_wt_lt h9 a b) (fun _ h => pos_wt_end h9 h)
    (fun _ hk => kdF_wt h9 hk) (by unfold n_wt; omega) hk

/-! ## The commits and waits at each copy -/

/-- Copy `c` comes after the commits of the tiles before its own. -/
theorem cm_cp {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) : cmT T (pos_cp c) = c / 8 := by
  unfold n_cp at hc
  rcases Nat.lt_or_ge c 8 with h | h
  · rw [cm_before h9]
    · omega
    · unfold pos_cp pos_cm; rw [if_pos (by omega), if_pos (by omega)]
      have := all_at preGetOK_ok (x := c) (by omega)
      interval_cases c <;> decide
  · have e := cm_between (T := T) (p := c / 8 - 1) (k := pos_cp c) h9 (by unfold n_cm; omega) ?_ ?_
    · rw [e]; omega
    · unfold pos_cp pos_cm
      by_cases hc16 : c < 16
      · rw [if_pos hc16, if_pos (by omega)]
        interval_cases c <;> decide
      · rw [if_neg hc16]
        have := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2
        by_cases hc24 : c < 24
        · rw [if_pos (show c / 8 - 1 < 2 by omega)]
          simp only [pre_cm, show c / 8 - 1 = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
          omega
        · rw [if_neg (show ¬ (c / 8 - 1 < 2) by omega), if_pos (show c / 8 - 1 < 2 + (T - 2) by omega)]
          omega
    · unfold pos_cp pos_cm
      by_cases hc16 : c < 16
      · rw [if_pos hc16, if_pos (by omega)]
        interval_cases c <;> decide
      · rw [if_neg hc16, if_neg (show ¬ (c / 8 - 1 + 1 < 2) by omega),
          if_pos (show c / 8 - 1 + 1 < 2 + (T - 2) by omega)]
        have := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2
        omega

theorem pos_cp_trip {c : Nat} (h : 16 ≤ c) : pos_cp c = 846 + 578 * ((c - 16) / 8) + trip_cp.getD ((c - 16) % 8) 0 := by
  unfold pos_cp; rw [if_neg (by omega)]

theorem pos_wt_0 (T : Nat) : pos_wt T 0 = 549 := by simp [pos_wt, pre_wt]
theorem pos_wt_trip {T p : Nat} (h1 : 1 ≤ p) (h2 : p < 1 + (T - 2)) : pos_wt T p = 1219 + 578 * (p - 1) := by
  unfold pos_wt; rw [if_neg (by omega), if_pos h2]
theorem pos_cm_1 (T : Nat) : pos_cm T 1 = 511 := by simp [pos_cm, pre_cm]
theorem pos_cm_trip {T p : Nat} (h1 : 2 ≤ p) (h2 : p < 2 + (T - 2)) : pos_cm T p = 877 + 578 * (p - 2) := by
  unfold pos_cm; rw [if_neg (by omega), if_pos h2]
theorem pos_cm_tail0 {T p : Nat} (h : p = 2 + (T - 2)) : pos_cm T p = barLast T + 176 := by
  unfold pos_cm; rw [if_neg (by omega), if_neg (by omega), show p - (2 + (T - 2)) = 0 by omega]; simp [tail_cm]

/-- Commits before wait `p` (for the waits through the trips). -/
theorem cm_wt {T p : Nat} (h9 : 9 ≤ T) (hp : p ≤ T - 2) : cmT T (pos_wt T p) = p + 2 := by
  have e := cm_between (T := T) (p := p + 1) (k := pos_wt T p) h9 (by unfold n_cm; omega) ?_ ?_
  · rw [e]
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rw [pos_wt_0, pos_cm_1]; omega
    · rw [pos_wt_trip (by omega) (by omega), pos_cm_trip (by omega) (by omega)]; omega
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rw [pos_wt_0, pos_cm_trip (by omega) (by omega)]; omega
    · rw [pos_wt_trip (by omega) (by omega)]
      by_cases hl : p + 1 + 1 < 2 + (T - 2)
      · rw [pos_cm_trip (by omega) hl]; omega
      · rw [pos_cm_tail0 (by omega)]; unfold barLast; omega

theorem depWt_trip {T p : Nat} (h9 : 9 ≤ T) (hp : p ≤ T - 2) : depWt T p = 1 := by
  unfold depWt n_wt; rw [if_neg (by omega)]

/-- At copy `c` of tile 2 or later, the copy groups of the tiles before the one before are done. -/
theorem lw_cp {T c : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) (h16 : 16 ≤ c) : lwT T (pos_cp c) = c / 8 - 1 := by
  unfold n_cp at hc
  have hj := (trip_get (j := (c - 16) % 8) (Nat.mod_lt _ (by omega))).2
  have hn : nwT T (pos_cp c) = c / 8 - 1 := by
    have e := nw_between (T := T) (p := c / 8 - 2) (k := pos_cp c) h9 (by unfold n_wt; omega) ?_ ?_
    · rw [e]; omega
    · rw [pos_cp_trip h16]
      by_cases h0 : c / 8 - 2 = 0
      · rw [h0, pos_wt_0]; omega
      · rw [pos_wt_trip (by omega) (by omega)]; omega
    · rw [pos_cp_trip h16, pos_wt_trip (by omega) (by omega)]; omega
  unfold lwT
  rw [hn, if_neg (by omega), cm_wt h9 (by omega), depWt_trip h9 (by omega)]
  omega

/-- A copy to a chunk an earlier copy wrote comes in a later group, after a wait that covers the
earlier one's group. -/
theorem keys_cp {T c c' : Nat} (h9 : 9 ≤ T) (hc : c < n_cp T) (hlt : c' < c) (hkey : keyCp c' = keyCp c) :
    cmT T (pos_cp c') < cmT T (pos_cp c) ∧ cmT T (pos_cp c') < lwT T (pos_cp c) := by
  unfold keyCp at hkey
  simp only [Prod.mk.injEq] at hkey
  have h24 : c' + 24 ≤ c := by omega
  rw [cm_cp h9 (by omega), cm_cp h9 hc, lw_cp h9 hc (by omega)]
  omega

/-! ## One place on -/

theorem cntT_mono (pk : Kd → Bool) (T : Nat) {a b : Nat} (h : a ≤ b) : cntT pk T a ≤ cntT pk T b := by
  unfold cntT
  rw [show b = a + (b - a) by omega, cntF_add]
  omega

theorem kdF_at_pre {T k : Nat} (h : k < 846) : kdF T k = preTab.lookup k := by unfold kdF; rw [if_pos h]
theorem kdF_at_trip {T k : Nat} (h1 : 846 ≤ k) (h2 : k ≤ barLast T) : kdF T k = tripTab.lookup ((k - 846) % 578) := by
  unfold kdF; rw [if_neg (by omega), if_pos h2]
theorem kdF_at_tail {T k : Nat} (h : barLast T < k) : kdF T k = tailTab.lookup (k - barLast T) := by
  have : 1221 ≤ barLast T := by unfold barLast; omega
  unfold kdF; rw [if_neg (by omega), if_neg (by omega)]

theorem lookup_none {L : List (Nat × Kd)} {t : Nat} (h : ∀ x ∈ L, x.1 ≠ t) : L.lookup t = none := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    have h1 : a ≠ t := h _ (List.mem_cons_self ..)
    simp only [List.lookup]
    rw [show (t == a) = false from by simp; omega]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem tail_keys : ∀ x ∈ tailTab, x.1 < 1476 := by decide

theorem tail_none {t : Nat} (h : 1476 ≤ t) : tailTab.lookup t = none :=
  lookup_none fun x hx => by have := tail_keys x hx; omega

theorem pos_wt_tail {T p : Nat} (h : 1 + (T - 2) ≤ p) : pos_wt T p = barLast T + tail_wt.getD (p - (1 + (T - 2))) 0 := by
  unfold pos_wt; rw [if_neg (by omega), if_neg (by omega)]

/-- The wait at wait `p`'s place has that wait's depth. -/
theorem kdF_wt_dep {T p : Nat} (h9 : 9 ≤ T) (hp : p < n_wt T) : kdF T (pos_wt T p) = some (.wait (depWt T p)) := by
  unfold n_wt at hp
  have hb : barLast T = 1221 + 578 * (T - 3) := rfl
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [pos_wt_0, kdF_at_pre (by omega)]
    unfold depWt n_wt; rw [if_neg (by omega)]; decide
  · by_cases ht : p < 1 + (T - 2)
    · rw [pos_wt_trip (by omega) ht, kdF_at_trip (by omega) (by omega),
        show (1219 + 578 * (p - 1) - 846) % 578 = 373 by omega, depWt_trip h9 (by omega)]
      decide
    · rw [pos_wt_tail (by omega)]
      unfold depWt n_wt
      rcases (show p - (1 + (T - 2)) = 0 ∨ p - (1 + (T - 2)) = 1 ∨ p - (1 + (T - 2)) = 2 by omega) with h | h | h <;>
        simp only [h, tail_wt, List.getD_cons_succ, List.getD_cons_zero]
      · rw [kdF_at_tail (by omega), Nat.add_sub_cancel_left, if_neg (by omega)]; decide
      · rw [kdF_at_tail (by omega), Nat.add_sub_cancel_left, if_neg (by omega)]; decide
      · rw [kdF_at_tail (by omega), Nat.add_sub_cancel_left, if_pos (by omega)]; decide

/-- A wait sits at one of the wait places, the one numbered by the waits before it. -/
theorem wt_at {T k n : Nat} (h9 : 9 ≤ T) (hk : k < endT T) (h : kdF T k = some (.wait n)) :
    nwT T k < n_wt T ∧ pos_wt T (nwT T k) = k ∧ n = depWt T (nwT T k) := by
  obtain ⟨p, hp, rfl⟩ := (kdF_wt h9 hk).mp (by rw [h]; rfl)
  have hc : nwT T (pos_wt T p) = p := cnt_wt h9 hp
  rw [hc]
  refine ⟨hp, rfl, ?_⟩
  rw [kdF_wt_dep h9 hp] at h
  injection h with h; injection h with h; exact h.symm

theorem nwT_succ (T k : Nat) : nwT T (k + 1) = nwT T k + (if (kdF T k).any isWaitK then 1 else 0) :=
  cntT_succ _ _ _

/-- The last-wait count over one place. -/
theorem lw_succ {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) :
    lwT T (k + 1) = (match kdT T k with | .wait n => cmT T k - n | _ => lwT T k) := by
  unfold kdT
  cases h : kdF T k with
  | none =>
    have : (kdF T k).any isWaitK = false := by rw [h]; rfl
    unfold lwT; rw [nwT_succ, this]; simp
  | some kd =>
    cases kd with
    | wait n =>
      obtain ⟨hp, hpos, hn⟩ := wt_at h9 hk h
      have : (kdF T k).any isWaitK = true := by rw [h]; rfl
      simp only [Option.getD_some]
      rw [hn]
      unfold lwT; rw [nwT_succ, this]
      simp only [ite_true, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, hpos]
    | _ =>
      have : (kdF T k).any isWaitK = false := by rw [h]; rfl
      unfold lwT; rw [nwT_succ, this]; simp

/-- The last-wait count stays at or below the commits. -/
theorem lw_le_cm {T k : Nat} (h9 : 9 ≤ T) : lwT T k ≤ cmT T k := by
  unfold lwT
  split
  · omega
  · rename_i h0
    have hlt : pos_wt T (nwT T k - 1) < k := by
      by_contra hge
      have hmono := cntT_mono isWaitK T (show k ≤ pos_wt T (nwT T k - 1) by omega)
      have hn : nwT T k ≤ n_wt T := by
        have := cntT_mono isWaitK T (show k ≤ k + endT T by omega)
        -- every wait place is below the end, so the count never passes the number of waits
        have e : ∀ j, cntT isWaitK T j ≤ n_wt T := by
          intro j
          induction j with
          | zero => unfold cntT cntF; simp
          | succ j ih =>
            rw [cntT_succ]
            split
            · rename_i hw
              rcases Nat.lt_or_ge j (endT T) with hj | hj
              · obtain ⟨q, hq, rfl⟩ := (kdF_wt h9 hj).mp hw
                have := cnt_wt h9 hq
                unfold n_wt at hq ⊢; omega
              · exfalso
                have hb : 1221 ≤ barLast T := by unfold barLast; omega
                rw [kdF_at_tail (by unfold endT at hj; omega), tail_none (by unfold endT at hj; omega)] at hw
                cases hw
            · omega
        exact e k
      have hc : nwT T (pos_wt T (nwT T k - 1)) = nwT T k - 1 := cnt_wt h9 (by omega)
      unfold nwT at hc hmono h0
      omega
    have := cntT_mono (· == .commit) T hlt.le
    unfold cmT
    omega

end Sol.TcAnyM.ThreadM
