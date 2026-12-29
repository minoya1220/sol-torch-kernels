import Sol.TcAnyS.Walk

/-! # A Boolean check of the three-trip relation on two concrete states -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG

def krelB (k : RegKey) (x y : SymTerm) : Bool :=
  match deltaOf k with
  | some δ => match x, y with
    | .const z, .const w => w == z + δ
    | _, _ => false
  | none =>
    if addrKey k then
      match x, y with
      | .app2 (.ibin .add t) X (.const c), .app2 (.ibin .add t') Y (.const c') =>
          t == t' && symTermEq (rn (ρL 768) X) Y && c' == c + 384 && symTermEq (uniP x) x && symTermEq (uniP y) y
      | _, _ => false
    else if ktKey k then
      (match ktMap k x with | some y' => symTermEq y' y | none => false) &&
        symTermEq (uniP x) x && symTermEq (uniP y) y
    else if IsAcc x then IsAcc y else symTermEq (rn (ρL 768) x) y

theorem deltaOf_none {k : RegKey} (h : deltaOf k = none) :
    k ≠ (3, 668) ∧ k ≠ (3, 631) ∧ k ≠ (4, 60) := by
  unfold deltaOf at h
  split_ifs at h with h1 h2 h3 <;> simp_all

theorem krelB_sound {k : RegKey} {x y : SymTerm} (h : krelB k x y = true) : KeyRel k x y := by
  unfold krelB at h
  split at h
  · rename_i δ hδ
    rw [keyRel_const hδ]
    split at h
    · rename_i z w; exact ⟨z, rfl, by rw [beq_iff_eq.mp h]⟩
    · cases h
  · rename_i hδ
    obtain ⟨n1, n2, n3⟩ := deltaOf_none hδ
    unfold KeyRel
    simp only [n1, n2, n3, if_false]
    split_ifs at h ⊢ with ha hkt hacc
    · split at h
      · rename_i t X c t' Y c'
        simp only [Bool.and_eq_true, beq_iff_eq, symTermEq_eq_beq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hu1⟩, hu2⟩ := h
        exact ⟨t, X, c, rfl, rfl, hu1, hu2⟩
      · cases h
    · simp only [Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq] at h
      obtain ⟨⟨hm, hu1⟩, hu2⟩ := h
      refine ⟨?_, hu1, hu2⟩
      split at hm
      · rename_i y' hy; simp only [symTermEq_eq_beq, beq_iff_eq] at hm; rw [hy, hm]
      · cases hm
    · exact h
    · exact (by simpa [symTermEq_eq_beq] using h : rn (ρL 768) x = y).symm

/-- The registers that must be present: every key the relation does not treat by renaming. -/
def shiftKeys : List RegKey := [(3, 668), (3, 630), (3, 631), (4, 60), (4, 61), (4, 62), (4, 63), (4, 64),
  (4, 65), (4, 66), (4, 67), (4, 68), (0, 43), (0, 45)]

theorem plainKey_of_not_shift {k : RegKey} (h : k ∉ shiftKeys) : PlainKey k := by
  obtain ⟨k1, k2⟩ := k
  have h' : ¬((k1 = 3 ∧ k2 = 668) ∨ (k1 = 3 ∧ k2 = 630) ∨ (k1 = 3 ∧ k2 = 631) ∨ (k1 = 4 ∧ 60 ≤ k2 ∧ k2 ≤ 68) ∨
      (k1 = 0 ∧ k2 = 43) ∨ (k1 = 0 ∧ k2 = 45)) := by
    intro hc; apply h
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [shiftKeys]
    · simp [shiftKeys]
    · simp [shiftKeys]
    · interval_cases k2 <;> simp [shiftKeys]
    · simp [shiftKeys]
    · simp [shiftKeys]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [addrKey, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le]
    omega
  · simp only [ktKey, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
    omega

def tripRelB (a b : PureRegs) : Bool :=
  symTermEq a.base b.base && (a.entries.map (·.1) == b.entries.map (·.1)) &&
    (a.entries.zip b.entries).all (fun p => krelB p.1.1 p.1.2 p.2.2) &&
    shiftKeys.all fun k => (a.entries.lookup k).isSome

theorem lookup_rel {la lb : List (RegKey × SymTerm)} (hk : la.map (·.1) = lb.map (·.1))
    (hz : (la.zip lb).all (fun p => krelB p.1.1 p.1.2 p.2.2) = true) (k : RegKey) :
    (la.lookup k = none ∧ lb.lookup k = none) ∨
      ∃ x y, la.lookup k = some x ∧ lb.lookup k = some y ∧ KeyRel k x y := by
  induction la generalizing lb with
  | nil => cases lb with | nil => left; exact ⟨rfl, rfl⟩ | cons => simp at hk
  | cons e l ih =>
    cases lb with
    | nil => simp at hk
    | cons e' l' =>
      simp only [List.map_cons, List.cons.injEq] at hk
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
      simp only [List.lookup, hk.1]
      by_cases hke : k == e'.1
      · simp only [hke]
        right
        refine ⟨e.2, e'.2, rfl, rfl, ?_⟩
        have := krelB_sound hz.1
        rw [hk.1] at this
        rw [beq_iff_eq.mp hke]; exact this
      · simp only [hke]; exact ih hk.2 hz.2

theorem tripRel_of {a b : PureRegs} (h : tripRelB a b = true) : TripRel a b := by
  simp only [tripRelB, Bool.and_eq_true, symTermEq_eq_beq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hb, hk⟩, hz⟩, hs⟩ := h
  refine ⟨hb, hk, ?_⟩
  intro τ i
  simp only [PureRegs.get]
  rcases lookup_rel hk (List.all_eq_true.mpr hz) (tyCode τ, i) with ⟨ha, hb'⟩ | ⟨x, y, ha, hb', hr⟩
  · rw [ha, hb']
    have hns : (tyCode τ, i) ∉ shiftKeys := by
      intro hm; have := hs _ hm; rw [ha] at this; cases this
    have hp := plainKey_of_not_shift hns
    have e := keyRel_plain hp (.var (.initReg (tyCode τ) i))
    rwa [rn_var, (ρL_loopRn (d := 768) (by norm_num)).initReg] at e
  · rw [ha, hb']; exact hr

end Sol.TcAnyS
