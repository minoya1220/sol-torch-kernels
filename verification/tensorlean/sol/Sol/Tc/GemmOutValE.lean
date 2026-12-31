import Sol.Tc.GemmOutTabE
import Sol.Tc.GemmOutG

/-! # The edge launch's output values

Each output half is the bf16 of the exact sum of row `r` of the CTA's A tile against row `cc` of its
B tile over the (64 * nT) columns, each element 0 past the matrix (`half_val`). As `GemmOutG`, on the
edge launch's valuation. -/

namespace Sol.Tc.GemmOutE
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmEnvE Sol.Tc.GemmFragE
open Sol.Tc.GemmOutG (addTree leaves tree_eval leaves_prod tree_num pack_num stwTreesOK srcTree leafRC cellOK ldVar valVars wrT2_get foldl_add_sum rowT_get kIdx mmaSites sum_flatMap' perm16 srcTree_o ldVar_eq valVars_eq)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Poly (pev eval InB sub add scale mul atom const)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le range256 stwTreesOK_ok)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)

/-- A product item's value, thread `o`'s. -/
def prodF (o : Fin 128) : Var → 𝕜
  | .warpValue s p 0 => Sol.Tc.mmaAcc (fragA L M₀ c o s (p / 256)) (fragB L M₀ c o s (p / 256))
      (fragC L M₀ c o s (p / 256)) (o.val % 32) (p / 16 % 16)
  | _ => 0

theorem tree_envP (o : Fin 128) {T : SymTerm} (hT : addTree T = true) :
    ∃ u, T.evalVal (envP L M₀ c o) M₀ = some u ∧
      FP.scalar .f32 u = some ((((leaves T).map (prodF L M₀ c o)).sum : 𝕜) : ExtReal 𝕜) := by
  apply tree_eval T hT
  intro v hv
  obtain ⟨s, p, rfl, hp⟩ := leaves_prod hT v hv
  simp [envP, hp, prodF]

theorem leafVals (o : Fin 128) {T : SymTerm} (hT : addTree T = true) :
    ∀ v ∈ leaves T, envP L M₀ c o v = some (.num .fp32 ((prodF L M₀ c o v : 𝕜) : ExtReal 𝕜)) := by
  intro v hv
  obtain ⟨s, p, rfl, hp⟩ := leaves_prod hT v hv
  simp [envP, hp, prodF]

/-- An epilogue store's value: the pair of its two trees' sums. -/
theorem stwV_eq (o : Fin 128) {site : Nat} {A T0 T1 : SymTerm}
    (hl : stwL.lookup site = some (A, .app2 (.pack .b64) T0 T1)) :
    stwV L M₀ c o site = some (.pair (.num .fp32 ((((leaves T0).map (prodF L M₀ c o)).sum : 𝕜) : ExtReal 𝕜))
      (.num .fp32 ((((leaves T1).map (prodF L M₀ c o)).sum : 𝕜) : ExtReal 𝕜))) := by
  have hok := List.all_eq_true.mp stwTreesOK_ok _ (Sol.Tc.GemmAddrG.lookup_mem (stwL_eq ▸ hl))
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨⟨h0, h1⟩, n0⟩, n1⟩ := hok
  simp only [stwV, hl, Option.bind_some, SymTerm.evalVal, Option.bind_eq_bind]
  rw [tree_num h0 (leafVals L M₀ c o h0) n0, Option.bind_some, tree_num h1 (leafVals L M₀ c o h1) n1,
    Option.bind_some, pack_num]

/-- An epilogue load element of thread `i`: the sum of the tree the check names. -/
theorem load_val (i : Fin 128) {s m : Nat} (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6)
    {o : Nat} {T : SymTerm} (hsrc : srcTree i.val s m = some (o, T)) (ho : o < 128) :
    envV L M₀ c i (.warpValue s 2 m) =
      some (.num .fp32 ((((leaves T).map (prodF L M₀ c ⟨o, ho⟩)).sum : 𝕜) : ExtReal 𝕜)) := by
  rw [envV_epi L M₀ c i s 2 m (Or.inl rfl)]
  have hx : 4 * (s - 749) + (m - 2) < 32 := by omega
  unfold srcTree at hsrc
  simp only [wrT2_get i.isLt hx] at hsrc
  generalize he : wrT.getD (32 * i.val + (4 * (s - 749) + (m - 2))) 0 = e at hsrc
  have he' : wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 = e := by rw [← he, Nat.add_assoc]
  split at hsrc
  · rename_i A T0 T1 hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hsrc
    obtain ⟨rfl, rfl⟩ := hsrc
    simp only [epiV, show ¬ (2 = 3 ∧ m = 1) by omega, show ¬ (2 = 3 ∧ m = 0) by omega, show ¬ (2 = 2 ∧ m = 1) by omega,
      if_false, show (2 = 2 ∧ 2 ≤ m ∧ m < 6 ∧ 749 ≤ s ∧ s < 757) by omega, if_true, he']
    rw [if_neg (by omega), if_pos (by simp), stwV_eq L M₀ c _ (stwL_eq ▸ hl), Option.bind_some]
    have hh : (GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4 < 2 := by omega
    rcases Nat.lt_or_ge ((GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4) 1 with hh0 | hh1
    · have : (GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4 = 0 := by omega
      rw [this]; simp [Val.partAt]
    · have : (GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4 = 1 := by omega
      rw [this]; simp [Val.partAt]
  · cases hsrc

/-- A product leaf of writer `o`: row `r` of the CTA's A tile against row `cc` of its B tile over
its k-chunk. -/
theorem leaf_prod (ha : InB Bd (aOf L c)) (o : Fin 128) {v : Var} {r cc ch : Nat}
    (h : leafRC o.val v = some (r, cc, ch)) :
    prodF L M₀ c o v = ((List.range 16).map fun k => Aval (aOf L c) M₀ (aBase (aOf L c)) r (16 * ch + k) *
      Bval (aOf L c) M₀ (bBase (aOf L c)) cc (16 * ch + k)).sum := by
  cases v with
  | warpValue s p m =>
    cases m with
    | succ m => simp [leafRC] at h
    | zero =>
      simp only [leafRC] at h
      split_ifs at h with hc
      obtain ⟨h6, hj, hsome, hsi, hn⟩ := hc
      rw [rowT_get hsi hn (by omega)] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨⟨As, Bs, Cs⟩, hl⟩ := Option.isSome_iff_exists.mp hsome
      simp only [prodF]
      rw [prod_eq L M₀ c ha o (mmaL_eq ▸ hl) hj, foldl_add_sum, zero_add, MmaShape.cAt_spec _ (by omega) _ hj]
  | _ => simp [leafRC] at h

/-- The CTA's product: row `r` of its A tile against row `cc` of its B tile over all (64 * nT) columns,
exactly. -/
def CvalT (r cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => Aval (aOf L c) M₀ (aBase (aOf L c)) r k * Bval (aOf L c) M₀ (bBase (aOf L c)) cc k).sum

/-- An output column: its tree's sum is `Cval r cc`. -/
theorem cell_sum (ha : InB Bd (aOf L c)) {t s m r cc : Nat} (h : cellOK t s m r cc = true) {o : Nat} {T : SymTerm}
    (hsrc : srcTree t s m = some (o, T)) (ho : o < 128) :
    ((leaves T).map (prodF L M₀ c ⟨o, ho⟩)).sum = CvalT L M₀ c r cc := by
  simp only [cellOK, hsrc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hlen⟩, hall⟩, hcnt⟩ := h
  let ch : Var → Nat := fun v => ((leafRC o v).map (·.2.2)).getD 99
  let G : Nat → 𝕜 := fun c' => ((List.range 16).map fun k => Aval (aOf L c) M₀ (aBase (aOf L c)) r (16 * c' + k) *
    Bval (aOf L c) M₀ (bBase (aOf L c)) cc (16 * c' + k)).sum
  have hpt : ∀ v ∈ leaves T, prodF L M₀ c ⟨o, ho⟩ v = G (ch v) := by
    intro v hv
    have := hall v hv
    rcases hrc : leafRC o v with _ | ⟨ra, rb, c'⟩
    · rw [hrc] at this; cases this
    rw [hrc] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [leaf_prod L M₀ c ha ⟨o, ho⟩ hrc]
    simp [ch, G, hrc]
  rw [List.map_congr_left hpt, show (fun a => G (ch a)) = G ∘ ch from rfl, ← List.map_map]
  have hperm : ((leaves T).map ch).Perm (List.range (4 * nT)) :=
    perm16 (by simpa using hlen) (fun c' hc' => by simpa [ch] using hcnt c' (List.mem_range.mpr hc'))
  rw [(hperm.map G).sum_eq, CvalT, range256, List.map_flatMap, sum_flatMap']
  simp [G, List.map_map, Function.comp_def]

/-- An output half: the bf16 of its column's sum. -/
theorem half_val (ha : InB Bd (aOf L c)) (i : Fin 128) {t : SymTerm} {s m r cc : Nat} (hv : ldVar t = some (s, m))
    (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6) (hc : cellOK i.val s m r cc = true) :
    t.evalVal (envV L M₀ c i) M₀ = some (.num .bf16 ((CvalT L M₀ c r cc : 𝕜) : ExtReal 𝕜)) := by
  obtain ⟨md, hmd, rfl⟩ := ldVar_eq hv
  have hc' := hc
  simp only [cellOK] at hc'
  rcases hsrc : srcTree i.val s m with _ | ⟨o, T⟩
  · rw [hsrc] at hc'; cases hc'
  have ho := srcTree_o hsrc
  have hl := load_val L M₀ c i h1 h2 h3 h4 hsrc ho
  rw [cell_sum L M₀ c ha hc hsrc ho] at hl
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hl, Option.bind_some]
  rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn1.evalVal_cvtData_flt_nosat M₀ md hmd .bf16 .f32 rfl rfl rfl rfl]
  simp [FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]

end Sol.Tc.GemmOutE
