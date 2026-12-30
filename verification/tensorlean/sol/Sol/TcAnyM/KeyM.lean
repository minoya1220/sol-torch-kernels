import Sol.TcAnyM.KeyTab
import Sol.TcAnyM.EventG
import Sol.TcAnyM.FinalM

/-! # The key formula against the recorded runs, and keys under the trip relation -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The tail's loop sites are at most 3 occurrences short of `T`; the others have no counter. -/
theorem tailK_ok : tailK.all (fun x => match x.2.2.2 with
    | some d => decide (1 ≤ d ∧ d ≤ 3)
    | none => (Sol.TcKS.GemmRunG.TL.K x.2.2.1).isNone) = true := by decide +kernel

/-- A key `i` trips (`3 i` occurrences) on, where the occurrence counts trips. -/
def occSh (i : Nat) (x : Kd × Nat × Option Nat) : Kd × Nat × Option Nat :=
  match x.2.2 with
  | some n => if 1 ≤ n then (x.1, x.2.1, some (n + 3 * i)) else x
  | none => x

theorem keyF_lt {T k : Nat} (hk : k < 846) : keyF T k = (preK.lookup k).map fun x => (x.1, x.2, some 0) := by
  unfold keyF; simp [hk]

theorem keyF_trip {T k : Nat} (h1 : 846 ≤ k) (h2 : k ≤ barLast T) :
    keyF T k = (tripK.lookup ((k - 846) % 578)).map fun x => (x.1, x.2.1, some (x.2.2 + (k - 846) / 578)) := by
  unfold keyF; simp [show ¬ k < 846 by omega, h2]

theorem keyF_tail {T k : Nat} (h2 : barLast T < k) :
    keyF T k = (tailK.lookup (k - barLast T)).map fun x => (x.1, x.2.1, some (tOcc T x.2.2)) := by
  unfold keyF; simp only [show ¬ k < 846 by unfold barLast at h2; omega, show ¬ k ≤ barLast T by omega, ite_false]

/-- In the trips, `i` trips on: the key `3 i` occurrences on. -/
theorem keyF_steady {T T' i s : Nat} (hs1 : 2400 ≤ s) (hs2 : s ≤ barLast T') (hk : s + 1734 * i ≤ barLast T) :
    keyF T (s + 1734 * i) = (keyF T' s).map (occSh i) := by
  rw [keyF_trip (by omega) hk, keyF_trip (by omega) hs2,
    show (s + 1734 * i - 846) % 578 = (s - 846) % 578 by omega]
  cases tripK.lookup ((s - 846) % 578) with
  | none => rfl
  | some x =>
    simp only [Option.map_some, occSh, show 1 ≤ x.2.2 + (s - 846) / 578 by omega, ite_true,
      Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem lookup_mem_tail {o : Nat} {x : Kd × Nat × Option Nat} (h : tailK.lookup o = some x) : (o, x) ∈ tailK := by
  have : ∀ L : List (Nat × Kd × Nat × Option Nat), L.lookup o = some x → (o, x) ∈ L := by
    intro L; induction L with
    | nil => simp [List.lookup]
    | cons y L ih =>
      obtain ⟨a, b⟩ := y
      simp only [List.lookup]
      split
      · rename_i he; simp only [beq_iff_eq] at he; subst he
        intro hb; simp only [Option.some.injEq] at hb; subst hb; exact List.mem_cons_self
      · exact fun h => List.mem_cons_of_mem _ (ih h)
  exact this _ h

/-- In the drain, `m` multiples on: the key `3 m` occurrences on. -/
theorem keyF_drain {T T0 m j : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hT : T = T0 + 3 * m) :
    keyF T (4134 + 1734 * m + j) = (keyF T0 (4134 + j)).map (occSh m) := by
  have hb : barLast T = barLast T0 + 1734 * m := by unfold barLast; rcases hT0 with rfl | rfl | rfl <;> omega
  have hb0 : 4134 < barLast T0 := by unfold barLast; rcases hT0 with rfl | rfl | rfl <;> omega
  by_cases h : 4134 + j ≤ barLast T0
  · rw [show 4134 + 1734 * m + j = (4134 + j) + 1734 * m by omega]
    exact keyF_steady (by omega) h (by omega)
  · rw [keyF_tail (show barLast T < 4134 + 1734 * m + j by omega), keyF_tail (show barLast T0 < 4134 + j by omega),
      show 4134 + 1734 * m + j - barLast T = 4134 + j - barLast T0 by omega]
    cases hx : tailK.lookup (4134 + j - barLast T0) with
    | none => rfl
    | some x =>
      have hm := List.all_eq_true.mp tailK_ok _ (lookup_mem_tail hx)
      obtain ⟨kd, s, d⟩ := x
      cases d with
      | none => simp [occSh, tOcc]
      | some d =>
        simp only [decide_eq_true_eq] at hm
        simp only [Option.map_some, occSh, tOcc, show 1 ≤ T0 - d by rcases hT0 with rfl | rfl | rfl <;> omega, ite_true,
          Option.some.injEq, Prod.mk.injEq, true_and]
        omega

set_option maxRecDepth 100000 in
theorem K_delta (s : Nat) : ∀ k, Sol.TcKS.GemmRunG.TL.K s = some k → deltaOf (tyCode B32, k) = some 3 := by
  intro k hk
  have : k = 668 := by
    have h' : Sol.TcKS.GemmRun.K s = some k := hk
    unfold Sol.TcKS.GemmRun.K at h'
    split at h' <;> simp_all
  subst this; rfl


set_option maxRecDepth 100000 in
theorem tcInfo_crel {i : Nat} {a b : CSt} (h : CRel (TripRel i) a b) {kd : Kd} {s n : Nat}
    (hx : tcInfo a = some (kd, s, some n)) (hz : n = 0 → Sol.TcKS.GemmRunG.TL.K s = none) :
    tcInfo b = some (occSh i (kd, s, some n)) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold tcInfo at hx ⊢
  rw [← h1, ← h2]
  split at hx
  · cases hx
  · rename_i hex
    simp only [hex, Bool.false_eq_true, ite_false]
    split at hx
    · rename_i f l
      split at hx
      · rename_i gi hgi
        split_ifs at hx with hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, ho⟩ := hx
        simp only [hk, ite_false, Option.some.injEq, Prod.mk.injEq, true_and, occSh]
        by_cases hn : 1 ≤ n
        · simp only [hn, ite_true]
          rw [occOf_shift h3 (K_delta _) ho hn]
        · simp only [hn, ite_false]
          have hK := hz (by omega)
          have : n = 0 := by omega
          subst this
          have ho' : occOf Sol.TcKS.GemmRunG.TL.K b.regs gi.site = some 0 := by unfold occOf; rw [hK]
          rw [ho']
      · cases hx
    · cases hx

end Sol.TcAnyM
