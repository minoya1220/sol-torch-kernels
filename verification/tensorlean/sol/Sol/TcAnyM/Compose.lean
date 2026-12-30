import Sol.TcAnyM.KtStepM

/-! # Composing the relation: one multiple of three trips after another

`TripRel 1` is the three-trip relation of the 16-tile trace; a state `TripRel 1`-related to `a`,
and `TripRel m`-related on to `c`, makes `a` and `c` `TripRel (m + 1)`-related. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m : Nat}

theorem rn_two (m : Nat) (X : SymTerm) : rn (ρL (768 * m)) (rn (ρL 768) X) = rn (ρL (768 * (m + 1))) X := by
  rw [rn_comp, ρL_add (by norm_num), show 768 * m + 768 = 768 * (m + 1) by ring]

theorem ktMap_comp {k : RegKey} (hk : ktKey k = true) {x y z : SymTerm} (h1 : ktMap 1 k x = some y)
    (h2 : ktMap m k y = some z) : ktMap (m + 1) k x = some z := by
  simp only [ktKey, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with (rfl | rfl) | rfl
  · simp only [ktMap, if_true] at h1 h2 ⊢
    split at h1
    · rename_i t W
      simp only [Option.some.injEq] at h1; subst h1
      simp only [nestN, Nat.mul_one] at h2
      simp only [Option.some.injEq] at h2; subst h2
      rw [show 3 * (m + 1) = 3 + 3 * m by ring, nestN_add]; rfl
    · cases h1
  · simp only [ktMap, if_true, show ((0 : Nat), (43 : Nat)) ≠ (3, 630) by decide, if_false] at h1 h2 ⊢
    split at h1
    · rename_i f z0 R
      simp only [Option.some.injEq] at h1; subst h1
      simp only [Option.some.injEq] at h2; subst h2
      rw [rn_two]; congr 3; push_cast; ring
    · cases h1
  · simp only [ktMap, show ((0 : Nat), (45 : Nat)) ≠ (3, 630) by decide,
      show ((0 : Nat), (45 : Nat)) ≠ (0, 43) by decide, if_false] at h1 h2 ⊢
    split at h1
    · rename_i f X c
      split at h1
      · rename_i t W
        simp only [Option.some.injEq] at h1; subst h1
        simp only [nestN, Nat.mul_one, Option.some.injEq] at h2; subst h2
        rw [show 3 * (m + 1) = 3 + 3 * m by ring, nestN_add]; rfl
      · cases h1
    · cases h1

theorem keyRel_comp {k : RegKey} {x y z : SymTerm} (h1 : KeyRel 1 k x y) (h2 : KeyRel m k y z) :
    KeyRel (m + 1) k x z := by
  unfold KeyRel at h1 h2 ⊢
  simp only [Nat.mul_one, Nat.cast_one, mul_one] at h1
  split_ifs at h1 h2 ⊢ with c1 c2 c3 c4 c5 c6
  · obtain ⟨z0, rfl, rfl⟩ := h1; obtain ⟨z1, e, rfl⟩ := h2; cases e
    exact ⟨z0, rfl, by congr 1; push_cast; ring⟩
  · obtain ⟨z0, rfl, rfl⟩ := h1; obtain ⟨z1, e, rfl⟩ := h2; cases e
    exact ⟨z0, rfl, by congr 1; push_cast; ring⟩
  · obtain ⟨z0, rfl, rfl⟩ := h1; obtain ⟨z1, e, rfl⟩ := h2; cases e
    exact ⟨z0, rfl, by congr 1; push_cast; ring⟩
  · obtain ⟨t, X, c, rfl, rfl, hux, -⟩ := h1
    obtain ⟨t', X', c', e, rfl, -, huz⟩ := h2
    simp only [SymTerm.app2.injEq, Fn2.ibin.injEq, true_and, SymTerm.const.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have e : c + 384 * ((m + 1 : Nat) : Int) = c + 384 + 384 * m := by push_cast; ring
    refine ⟨t, X, c, rfl, ?_, hux, ?_⟩
    · rw [rn_two, e]
    · exact huz
  · obtain ⟨h1, hux, -⟩ := h1
    obtain ⟨h2, -, huz⟩ := h2
    exact ⟨ktMap_comp c5 h1 h2, hux, huz⟩
  · obtain ⟨hax, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    obtain ⟨f, p, q, rfl⟩ : ∃ f p q, x = .app2 f p q := by
      cases x <;> simp [IsAcc] at hax; exact ⟨_, _, _, rfl⟩
    exact ⟨hax, accExtB_comp h1 h2⟩
  · exact valExt_comp h1 h2
  all_goals first
    | exact h2
    | (rw [h2, h1, rn_two])
    | (subst h1; rw [isAcc_rn] at *; simp_all)

theorem tripRel_comp {a b c : PureRegs} (h1 : TripRel 1 a b) (h2 : TripRel m b c) : TripRel (m + 1) a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun τ i => keyRel_comp (h1.2.2 τ i) (h2.2.2 τ i)⟩

theorem cRel_comp {a b c : CSt} (h1 : CRel (TripRel 1) a b) (h2 : CRel (TripRel m) b c) :
    CRel (TripRel (m + 1)) a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, tripRel_comp h1.2.2 h2.2.2⟩

theorem ktMap_one (k : RegKey) (x : SymTerm) : ktMap 1 k x = Sol.TcAnyS.ktMap k x := by
  unfold ktMap Sol.TcAnyS.ktMap
  simp only [Nat.mul_one, Nat.cast_one, mul_one]
  rfl

/-- The 16-tile trace's three-trip relation is the relation for one multiple. -/
theorem keyRel_one {k : RegKey} {x y : SymTerm} (hk : accKeyB k = false) (hp : packKeyB k = false)
    (h : Sol.TcAnyS.KeyRel k x y) : KeyRel 1 k x y := by
  unfold Sol.TcAnyS.KeyRel at h
  unfold KeyRel
  simp only [Nat.mul_one, Nat.cast_one, mul_one, ktMap_one, hk, hp, Bool.false_eq_true, if_false]
  exact h

theorem tyCode_three {τ : Ty} (h : tyCode τ = 3) : τ = .bits .w32 := by
  cases τ with
  | pred => simp [tyCode] at h
  | bits w => cases w <;> simp [tyCode] at h ⊢

/-- The 16-tile relation plus the chains three trips on: the relation for one multiple. -/
theorem tripRel_one {a b : PureRegs} (h : Sol.TcAnyS.TripRel a b)
    (hc : ∀ i ∈ accIdx ++ accIdxM, IsAcc (a.get (.bits .w32) i) = true ∧
      accExtB (mirB i) 1 (a.get (.bits .w32) i) = some (b.get (.bits .w32) i))
    (hpc : ∀ τ i, packKeyB (tyCode τ, i) = true → ∃ z, a.get τ i = .const z) :
    TripRel 1 a b := by
  refine ⟨h.1, h.2.1, fun τ i => ?_⟩
  cases hk : accKeyB (tyCode τ, i)
  · cases hp : packKeyB (tyCode τ, i)
    · exact keyRel_one hk hp (h.2.2 τ i)
    · obtain ⟨z, hz⟩ := hpc τ i hp
      have hr := h.2.2 τ i
      have n : addrKey (tyCode τ, i) = false ∧ ktKey (tyCode τ, i) = false ∧ (tyCode τ, i) ≠ (3, 668) ∧
          (tyCode τ, i) ≠ (3, 631) ∧ (tyCode τ, i) ≠ (4, 60) := by
        simp only [packKeyB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨e1, e2⟩, e3⟩ := hp
        refine ⟨by simp [addrKey, e1]; omega, by simp [ktKey, e1], by simp [e1], by simp [e1], ?_⟩
        simp [e1]; omega
      obtain ⟨n4, n5, n1, n2, n3⟩ := n
      unfold Sol.TcAnyS.KeyRel at hr
      simp only [n1, n2, n3, n4, n5, if_false, Bool.false_eq_true, hz] at hr
      unfold KeyRel
      simp only [n1, n2, n3, n4, n5, hk, hp, if_false, if_true, Bool.false_eq_true, hz]
      simp only [IsAcc, Bool.false_eq_true, if_false, rn_const] at hr
      rw [hr]; rfl
  · have hk' := hk
    simp only [accKeyB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at hk'
    obtain ⟨h3, hm⟩ := hk'
    have hτ := tyCode_three h3
    subst hτ
    obtain ⟨n1, n2, n3, n4, n5⟩ := accKey_other hk
    unfold KeyRel
    simp only [n1, n2, n3, n4, n5, hk, if_false, if_true, Bool.false_eq_true]
    exact hc i (List.mem_append.mpr hm)

theorem cRel_one {a b : CSt} (h : CRel Sol.TcAnyS.TripRel a b)
    (hc : ∀ i ∈ accIdx ++ accIdxM, IsAcc (a.regs.get (.bits .w32) i) = true ∧
      accExtB (mirB i) 1 (a.regs.get (.bits .w32) i) = some (b.regs.get (.bits .w32) i))
    (hpc : ∀ τ i, packKeyB (tyCode τ, i) = true → ∃ z, a.regs.get τ i = .const z) :
    CRel (TripRel 1) a b :=
  ⟨h.1, h.2.1, tripRel_one h.2.2 hc hpc⟩

end Sol.TcAnyM
