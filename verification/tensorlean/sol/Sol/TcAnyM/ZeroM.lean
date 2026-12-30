import Sol.TcAnyM.BaseM

/-! # Zero multiples: the state at step 2400 is related to itself with no shift

For `T = T0` tiles (no extra trips) the steady part is empty: the state at step 2400 is related to
itself by `TripRel 0` (`cRel_zero`). -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

theorem accExtL_zero (L : List SymTerm) : accExtL 0 L = L := by
  simp only [accExtL, Nat.mul_zero, ρL_zero, rn_id, preB, List.append_nil]
  rw [show (rn id : SymTerm → SymTerm) = id from funext rn_id, List.map_id, List.take_append_drop]

theorem chainOfR_chainR (f : Fn2) : ∀ x : SymTerm, chainOfR f (chainR f x).1 (chainR f x).2 = x
  | .app2 g r s => by
    by_cases h : g = f
    · subst h; simp [chainR, chainOfR, chainOfR_chainR g r]
    · simp [chainR, h, chainOfR]
  | .const _ => rfl
  | .var _ => rfl
  | .unknown => rfl
  | .app1 _ _ => rfl
  | .app3 _ _ _ _ => rfl

theorem accExtB_zero {b : Bool} {m : Nat} {x y : SymTerm} (h : accExtB b m x = some y) : accExtB b 0 x = some x := by
  cases b
  · simp only [accExtB, Bool.false_eq_true, if_false] at h ⊢
    unfold accExt at h ⊢
    split at h
    · rename_i f p q
      split at h
      · rename_i hc
        rw [if_pos hc, accExtL_zero]
        simp only [Bool.and_eq_true, symTermEq_iff] at hc
        have := chainOf_chainL f (.app2 f p q)
        rw [hc.2] at this
        rw [this]
      · cases h
    · cases h
  · simp only [accExtB, if_true] at h ⊢
    unfold accExtM at h ⊢
    split at h
    · rename_i f p q
      split at h
      · rename_i hc
        rw [if_pos hc, accExtL_zero]
        simp only [Bool.and_eq_true, symTermEq_iff] at hc
        have := chainOfR_chainR f (.app2 f p q)
        rw [hc.2] at this
        rw [this]
      · cases h
    · cases h

theorem ktMap_zero {k : RegKey} {x y : SymTerm} (h : Sol.TcAnyS.ktMap k x = some y) : ktMap 0 k x = some x := by
  unfold Sol.TcAnyS.ktMap at h
  unfold ktMap
  split_ifs at h ⊢
  · split at h
    · simp [nestN]
    · cases h
  · split at h
    · simp [ρL_zero, rn_id]
    · cases h
  · split at h
    · split at h
      · simp [nestN]
      · cases h
    · cases h

theorem keyRel_zero {k : RegKey} {x y : SymTerm} (hk : accKeyB k = false) (hp : packKeyB k = false)
    (h : Sol.TcAnyS.KeyRel k x y) : KeyRel 0 k x x := by
  unfold Sol.TcAnyS.KeyRel at h
  unfold KeyRel
  simp only [Nat.mul_zero, Nat.add_zero, ρL_zero, rn_id, hk, hp, Bool.false_eq_true, if_false]
  by_cases h1 : k = (3, 668)
  · simp only [h1, if_true] at h ⊢; obtain ⟨z, rfl, -⟩ := h; exact ⟨z, rfl, by simp⟩
  simp only [h1, if_false] at h ⊢
  by_cases h2 : k = (3, 631)
  · simp only [h2, if_true] at h ⊢; obtain ⟨z, rfl, -⟩ := h; exact ⟨z, rfl, by simp⟩
  simp only [h2, if_false] at h ⊢
  by_cases h3 : k = (4, 60)
  · simp only [h3, if_true] at h ⊢; obtain ⟨z, rfl, -⟩ := h; exact ⟨z, rfl, by simp⟩
  simp only [h3, if_false] at h ⊢
  by_cases h4 : addrKey k = true
  · simp only [h4, if_true] at h ⊢
    obtain ⟨t, X, c, rfl, -, hu, -⟩ := h
    exact ⟨t, X, c, rfl, by simp, hu, hu⟩
  simp only [h4, if_false, Bool.false_eq_true] at h ⊢
  by_cases h5 : ktKey k = true
  · simp only [h5, if_true] at h ⊢
    obtain ⟨hm, hu, -⟩ := h
    exact ⟨ktMap_zero hm, hu, hu⟩
  simp only [h5, if_false, Bool.false_eq_true] at h ⊢
  split_ifs <;> trivial

/-- The relation with no shift, from the 16-tile relation's shapes. -/
theorem tripRel_zero {a b : PureRegs} (h : Sol.TcAnyS.TripRel a b)
    (hc : ∀ i ∈ accIdx ++ accIdxM, IsAcc (a.get (.bits .w32) i) = true ∧
      accExtB (mirB i) 1 (a.get (.bits .w32) i) = some (b.get (.bits .w32) i))
    (hpc : ∀ τ i, packKeyB (tyCode τ, i) = true → ∃ z, a.get τ i = .const z) :
    TripRel 0 a a := by
  refine ⟨rfl, rfl, fun τ i => ?_⟩
  cases hk : accKeyB (tyCode τ, i)
  · cases hp : packKeyB (tyCode τ, i)
    · exact keyRel_zero hk hp (h.2.2 τ i)
    · obtain ⟨z, hz⟩ := hpc τ i hp
      have n : addrKey (tyCode τ, i) = false ∧ ktKey (tyCode τ, i) = false ∧ (tyCode τ, i) ≠ (3, 668) ∧
          (tyCode τ, i) ≠ (3, 631) ∧ (tyCode τ, i) ≠ (4, 60) := by
        simp only [packKeyB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨e1, e2⟩, e3⟩ := hp
        refine ⟨by simp [addrKey, e1]; omega, by simp [ktKey, e1], by simp [e1], by simp [e1], ?_⟩
        simp [e1]; omega
      obtain ⟨n4, n5, n1, n2, n3⟩ := n
      unfold KeyRel
      simp only [n1, n2, n3, n4, n5, hk, hp, if_false, if_true, Bool.false_eq_true, hz]
      rfl
  · have hk' := hk
    simp only [accKeyB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at hk'
    obtain ⟨h3, hm⟩ := hk'
    have hτ := tyCode_three h3
    subst hτ
    obtain ⟨n1, n2, n3, n4, n5⟩ := accKey_other hk
    unfold KeyRel
    simp only [n1, n2, n3, n4, n5, hk, if_false, if_true, Bool.false_eq_true]
    obtain ⟨ha, hb⟩ := hc i (List.mem_append.mpr hm)
    exact ⟨ha, accExtB_zero hb⟩

theorem cRel_zero : CRel (TripRel 0) (ck 12) (ck 12) := by
  refine ⟨rfl, rfl, tripRel_zero base_rel.2.2 (fun i hi => ?_) pack_const⟩
  have := List.all_eq_true.mp accBase_ok i hi
  simp only [Bool.and_eq_true] at this
  obtain ⟨ha, hb⟩ := this
  refine ⟨ha, ?_⟩
  split at hb
  · rename_i y hy
    rw [hy, (symTermEq_iff _ _).mp hb]
  · cases hb

end Sol.TcAnyM
