import Sol.TcAnyM.EpiWT

/-! # The output writes' values, for `T` tiles

Each output write of thread `i` of CTA `c` writes C's tile row `r`, columns `cc` and `cc + 1`, with
the bf16 of the exact sums of row `r` of the CTA's A tile against rows `cc` and `cc + 1` of its B tile
over all `64 T` columns (`out_valT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The CTA's product: row `r` of its A tile against row `cc` of its B tile over all `64 T` columns. -/
def CvalTT (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (T r cc : Nat) : 𝕜 :=
  ((List.range (64 * T)).map fun k => AvT M₀ (eval (aOfT L T c) baseAT) T r k *
    AvT M₀ (eval (aOfT L T c) baseBT) T cc k).sum

theorem pack_numT {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (q : PackTy) (f g : Spec.Numerics.FloatFormat)
    (x y : ExtReal 𝕜) :
    Fn2.evalVal env M (.pack q) (.num f x) (.num g y) = some (.pair (.num f x) (.num g y)) := by
  cases q <;> rfl

/-- A chain with at least one product evaluates to an f32 number. -/
theorem build_num {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {p : CP} (hp : p.ok = true) (n : Nat) {u : Val 𝕜}
    (hu : (p.build (n + 1)).evalVal env M = some u) {x : 𝕜} (hx : FP.scalar .f32 u = some (x : ExtReal 𝕜)) :
    u = .num .fp32 (x : ExtReal 𝕜) := by
  obtain ⟨hg4, -, -, md, hf, hm⟩ := CP.ok_parts hp
  obtain ⟨s, L, hL⟩ := canon_cons p.g hg4 p.j n
  have hform : ∃ a b, p.build (n + 1) = .app2 (.fbin .add md .f32) a b := by
    simp only [CP.build, chainB, hL, hf]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨a, b, he⟩ := hform
  rw [he] at hu
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at hu
  rcases ha : a.evalVal env M with _ | va <;> rw [ha] at hu
  · cases hu
  rcases hb : b.evalVal env M with _ | vb <;> rw [hb] at hu
  · cases hu
  simp only [Option.bind_some] at hu
  rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn2.evalVal_fbin_nosat env M .add md hm .f32 rfl] at hu
  rcases h1 : FP.scalar .f32 va with _ | x1 <;> rw [h1] at hu
  · cases hu
  rcases h2 : FP.scalar .f32 vb with _ | x2 <;> rw [h2] at hu
  · cases hu
  simp only [Option.bind_some] at hu
  rcases h3 : FP.bin .add x1 x2 with _ | z <;> rw [h3] at hu
  · cases hu
  simp only [Option.map_some, Option.some.injEq] at hu
  subst hu
  simp only [FP.scalar, FTy.packed, FTy.fmt, Bool.false_eq_true, ↓reduceIte, FP.ofVal, Option.some.injEq] at hx
  simp only [FTy.fmt, hx]

theorem ldVarT_eq {t : SymTerm} {s m' : Nat} (h : ldVarT t = some (s, m')) :
    ∃ md : FMods, md.sat = false ∧
      t = .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m')) := by
  unfold ldVarT at h
  split at h
  · rename_i md s' m''
    split at h
    · cases h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨md, by simpa using hs, rfl⟩
  · cases h

theorem valVarsT_eq {v : SymTerm} {s1 m1 s2 m2 : Nat} (h : valVarsT v = some ((s1, m1), (s2, m2))) :
    ∃ a b, v = .app2 (.pack .b32) a b ∧ ldVarT a = some (s1, m1) ∧ ldVarT b = some (s2, m2) := by
  unfold valVarsT at h
  split at h
  · rename_i a b
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨a, b, rfl, hx, hy⟩
    · cases h
  · cases h

section Launch
variable {L : Launch 𝕜} {T pA pB pC Z B9 : Nat} (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z)
  (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true) (hsok : srcOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
  (hcell : ∀ {site : Nat} {A V0 : SymTerm} {q : PackTy} {p1 p2 : CP}, (stwOf T0).lookup site = some (A, V0) →
    readV V0 = some (q, p1, p2) → cpCellOK p1 = true ∧ cpCellOK p2 = true)
include hF hz h9 hok hsok hM hT0 hm hT h4

/-- The value of a stored chain at thread `o`: an f32 number, the chain's product. -/
theorem chain_numT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128) {p : CP} (hp : p.ok = true)
    (hc : cpCellOK p = true) :
    (p.build T).evalVal (envP L M₀ c M T o) M₀ = some (.num .fp32 ((CvalTT L M₀ c T
      (RAs (p.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p.j).1)
      (RBs (p.g.headD 0) (o.val / 32) + 8 * boS (p.g.headD 0) + (MmaShape.cAt (o.val % 32) p.j).2) : 𝕜) :
        ExtReal 𝕜)) := by
  have h9T : 9 ≤ T := by omega
  obtain ⟨u, hu, hs⟩ := build_rowcol hF hz h9 hok hsok hM h9T h4 M₀ c o hp hc
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rw [hu, build_num hp n hu hs]
  rfl

/-- An epilogue store's value at writer `o`: the pair of its two chains' products. -/
theorem stwV_eqT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128) {site : Nat} {A V0 : SymTerm}
    (hl : (stwOf T0).lookup site = some (A, V0)) {q : PackTy} {p1 p2 : CP} (hr : readV V0 = some (q, p1, p2))
    (hc1 : cpCellOK p1 = true) (hc2 : cpCellOK p2 = true) :
    stwV L M₀ c M T T0 m o site = some (.pair
      (.num .fp32 ((CvalTT L M₀ c T (RAs (p1.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p1.j).1)
        (RBs (p1.g.headD 0) (o.val / 32) + 8 * boS (p1.g.headD 0) + (MmaShape.cAt (o.val % 32) p1.j).2) : 𝕜) :
          ExtReal 𝕜))
      (.num .fp32 ((CvalTT L M₀ c T (RAs (p2.g.headD 0) (o.val / 32) + (MmaShape.cAt (o.val % 32) p2.j).1)
        (RBs (p2.g.headD 0) (o.val / 32) + 8 * boS (p2.g.headD 0) + (MmaShape.cAt (o.val % 32) p2.j).2) : 𝕜) :
          ExtReal 𝕜))) := by
  have hx := lookup_stwExt (m := m) hl
  obtain ⟨q', p1', p2', h1, h2, -, hV, V0', hl', hr'⟩ := stwExt_canon hT0 hx
  rw [hl] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨-, rfl⟩ := hl'
  rw [hr] at hr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl, rfl⟩ := hr'
  simp only [stwV, hx, Option.bind_some]
  rw [hV, ← hT]
  simp only [packV, SymTerm.evalVal, Option.bind_eq_bind]
  rw [chain_numT hF hz h9 hok hsok hM hT0 hm hT h4 M₀ c o h1 hc1, Option.bind_some,
    chain_numT hF hz h9 hok hsok hM hT0 hm hT h4 M₀ c o h2 hc2, Option.bind_some, pack_numT]

include hcell in
/-- **An output half**: the bf16 of the product its cell check names. -/
theorem half_valT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (i : Fin 128) {t : SymTerm} {s m' r cc : Nat}
    (hv : ldVarT t = some (s, m')) (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m') (h5 : m' < 6)
    (hc : cellT T0 i.val s m' r cc = true) :
    t.evalVal (envT L M₀ c M T T0 m i) M₀ = some (.num .bf16 ((CvalTT L M₀ c T r cc : 𝕜) : ExtReal 𝕜)) := by
  obtain ⟨md, hmd, rfl⟩ := ldVarT_eq hv
  unfold cellT at hc
  rcases hsc : srcCP T0 i.val s m' with _ | ⟨o, p⟩
  · rw [hsc] at hc; cases hc
  rw [hsc] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨-, hR⟩, hC⟩ := hc
  unfold srcCP at hsc
  generalize he : wrTT.getD (32 * i.val + 4 * (s - 749) + (m' - 2)) 0 = e at hsc
  simp only at hsc
  split at hsc
  · rename_i A V0 hl
    split at hsc
    · rename_i q p1 p2 hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hsc
      obtain ⟨rfl, rfl⟩ := hsc
      have hlk : (stwOf T0).lookup (711 + e % 16) = some (A, V0) := hl
      have hcb := hcell hlk hr
      have hepi : envT L M₀ c M T T0 m i (.warpValue s 2 m') =
          (stwV L M₀ c M T T0 m ⟨e / 16 % 128, Nat.mod_lt _ (by omega)⟩ (711 + e % 16)).bind
            (Val.partAt 1 ((ldAT i.val s + 4 * (m' - 2)) % 8 / 4)) := by
        rw [envT_epi L M₀ c M T T0 m i s 2 m' (Or.inl rfl)]
        simp only [epiV, show ¬ (2 = 3 ∧ m' = 1) by omega, show ¬ (2 = 3 ∧ m' = 0) by omega,
          show ¬ (2 = 2 ∧ m' = 1) by omega, if_false]
        rw [if_neg (by omega), if_pos ⟨trivial, h3, h5, h1, h2⟩]
        subst he
        rfl
      rw [stwV_eqT hF hz h9 hok hsok hM hT0 hm hT h4 M₀ c _ hlk hr hcb.1 hcb.2, Option.bind_some] at hepi
      simp only [SymTerm.evalVal, Option.bind_eq_bind]
      rw [hepi]
      by_cases hh : (ldAT i.val s + 4 * (m' - 2)) % 8 / 4 = 0
      · simp only [hh, if_true] at hR hC
        rw [hh]
        simp only [Val.partAt, show (0 : Nat) < 2 ^ 0 by norm_num, if_true, Option.bind_some]
        rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn1.evalVal_cvtData_flt_nosat M₀ md hmd .bf16 .f32 rfl rfl rfl rfl]
        simp only [hR, hC]
        simp [FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]
      · have hh1 : (ldAT i.val s + 4 * (m' - 2)) % 8 / 4 = 1 := by omega
        simp only [hh, if_false] at hR hC
        rw [hh1]
        simp only [Val.partAt, show ¬ ((1 : Nat) < 2 ^ 0) by norm_num, if_false, show 1 - 2 ^ 0 = 0 by norm_num,
          if_true, Option.bind_some]
        rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn1.evalVal_cvtData_flt_nosat M₀ md hmd .bf16 .f32 rfl rfl rfl rfl]
        simp only [hR, hC]
        simp [FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]
    · cases hsc
  · cases hsc

end Launch

end Sol.TcAnyM.ThreadM
