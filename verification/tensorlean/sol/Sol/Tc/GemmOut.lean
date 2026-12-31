import Sol.Tc.GemmOutP0
import Sol.Tc.GemmOutP1
import Sol.Tc.GemmOutP2
import Sol.Tc.GemmOutP3
import Sol.Tc.GemmOutP4
import Sol.Tc.GemmOutP5
import Sol.Tc.GemmOutP6
import Sol.Tc.GemmOutP7
import Sol.Tc.GemmCover

/-! # The GEMM's function

Each output write stores, for its row `r` and columns `cc`, `cc + 1`, the bf16 of the exact sums of
row `r` of A against rows `cc` and `cc + 1` of B (`out_val`); every cell of the C tile is written
(`cover`); with the grid theorem, the final memory holds those values (`gemm_correct`). -/

namespace Sol.Tc.GemmOut
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRun Sol.Tc.GemmAddr Sol.Tc.GemmEnv Sol.Tc.GemmInv
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmFrag Sol.Tc.GemmGrid

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem pack_num {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} (q : PackTy) (f g : Spec.Numerics.FloatFormat) (x y : ExtReal 𝕜) :
    Fn2.evalVal env M (.pack q) (.num f x) (.num g y) = some (.pair (.num f x) (.num g y)) := by
  cases q <;> rfl

theorem leaves_prod : ∀ {t : SymTerm}, addTree t = true → ∀ v ∈ leaves t, ∃ s p, v = .warpValue s p 0 ∧ p % 16 = 6
  | .const _, _, v, hv => by simp [leaves] at hv
  | .unknown, _, v, hv => by simp [leaves] at hv
  | .var x, h, v, hv => by
    simp only [leaves, List.mem_singleton] at hv; subst hv
    unfold addTree at h
    split at h <;> simp_all
  | .app1 _ _, _, v, hv => by simp [leaves] at hv
  | .app2 f a b, h, v, hv => by
    have hab : addTree a = true ∧ addTree b = true := by
      unfold addTree at h; split at h <;> simp_all
    simp only [leaves, List.mem_append] at hv
    rcases hv with hv | hv
    · exact leaves_prod hab.1 v hv
    · exact leaves_prod hab.2 v hv
  | .app3 _ _ _ _, _, v, hv => by simp [leaves] at hv

/-- A tree with leaves has a float value. -/
theorem tree_num {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {f : Var → 𝕜} {t : SymTerm} (h : addTree t = true)
    (hl : ∀ v ∈ leaves t, env v = some (.num .fp32 (f v : ExtReal 𝕜))) (hne : leaves t ≠ []) :
    t.evalVal env M = some (.num .fp32 ((((leaves t).map f).sum : 𝕜) : ExtReal 𝕜)) := by
  cases t with
  | var v => simpa [leaves, SymTerm.evalVal] using hl v (by simp [leaves])
  | app2 f2 a b =>
    have hx : ∃ m : FMods, f2 = .fbin .add m .f32 ∧ m.sat = false ∧ addTree a = true ∧ addTree b = true := by
      unfold addTree at h
      split at h
      all_goals first
        | (rename_i m a' b' he
           obtain ⟨h1, h2, h3⟩ := he
           simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
           exact ⟨m, h1, h.1.1, h2 ▸ h.1.2, h3 ▸ h.2⟩)
        | simp_all
    obtain ⟨m, rfl, hm, ha, hb⟩ := hx
    obtain ⟨u, hu, hsu⟩ := tree_eval (M := M) a ha (fun v hv => hl v (by simp [leaves, hv]))
    obtain ⟨w, hw, hsw⟩ := tree_eval (M := M) b hb (fun v hv => hl v (by simp [leaves, hv]))
    simp only [SymTerm.evalVal, Option.bind_eq_bind]
    rw [hu, Option.bind_some, hw, Option.bind_some,
      PtxSem.Symbolic.Reconstruct.Bridge.Fn2.evalVal_fbin_nosat env M .add m hm .f32 rfl, hsu, hsw]
    simp [leaves, FP.bin, FP.add, FTy.fmt, List.sum_append]
  | const z => simp [leaves] at hne
  | unknown => simp [leaves] at hne
  | app1 _ _ => simp [leaves] at hne
  | app3 _ _ _ _ => simp [leaves] at hne

variable (Lg : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin Lg.nctaid.size)

/-- A product item's value, thread `o`'s. -/
def prodF (o : Fin 128) : Var → 𝕜
  | .warpValue s p 0 => Sol.Tc.mmaAcc (fragA Lg M₀ c o s (p / 256)) (fragB Lg M₀ c o s (p / 256))
      (fragC Lg M₀ c o s (p / 256)) (o.val % 32) (p / 16 % 16)
  | _ => 0

theorem tree_envP (o : Fin 128) {T : SymTerm} (hT : addTree T = true) :
    ∃ u, T.evalVal (envP Lg M₀ c o) M₀ = some u ∧
      FP.scalar .f32 u = some ((((leaves T).map (prodF Lg M₀ c o)).sum : 𝕜) : ExtReal 𝕜) := by
  apply tree_eval T hT
  intro v hv
  obtain ⟨s, p, rfl, hp⟩ := leaves_prod hT v hv
  simp [envP, hp, prodF]

/-- Each stored pair is two such trees. -/
def stwTreesOK : Bool := stwL.all fun (_, _, V) => match V with
  | .app2 (.pack .b64) T0 T1 => addTree T0 && addTree T1 && !(leaves T0).isEmpty && !(leaves T1).isEmpty
  | _ => false

set_option maxRecDepth 100000 in
theorem stwTreesOK_ok : stwTreesOK = true := by decide +kernel

theorem leafVals (o : Fin 128) {T : SymTerm} (hT : addTree T = true) :
    ∀ v ∈ leaves T, envP Lg M₀ c o v = some (.num .fp32 ((prodF Lg M₀ c o v : 𝕜) : ExtReal 𝕜)) := by
  intro v hv
  obtain ⟨s, p, rfl, hp⟩ := leaves_prod hT v hv
  simp [envP, hp, prodF]

/-- An epilogue store's value: the pair of its two trees' sums. -/
theorem stwV_eq (o : Fin 128) {site : Nat} {A T0 T1 : SymTerm}
    (hl : stwL.lookup site = some (A, .app2 (.pack .b64) T0 T1)) :
    stwV Lg M₀ c o site = some (.pair (.num .fp32 ((((leaves T0).map (prodF Lg M₀ c o)).sum : 𝕜) : ExtReal 𝕜))
      (.num .fp32 ((((leaves T1).map (prodF Lg M₀ c o)).sum : 𝕜) : ExtReal 𝕜))) := by
  have hok := List.all_eq_true.mp stwTreesOK_ok _ (lookup_mem hl)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨⟨h0, h1⟩, n0⟩, n1⟩ := hok
  simp only [stwV, hl, Option.bind_some, SymTerm.evalVal, Option.bind_eq_bind]
  rw [tree_num h0 (leafVals Lg M₀ c o h0) n0, Option.bind_some, tree_num h1 (leafVals Lg M₀ c o h1) n1,
    Option.bind_some, pack_num]

/-- An epilogue load element of thread `i`: the sum of the tree the check names. -/
theorem load_val (i : Fin 128) {s m : Nat} (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6)
    {o : Nat} {T : SymTerm} (hsrc : srcTree i.val s m = some (o, T)) (ho : o < 128) :
    envV Lg M₀ c i (.warpValue s 2 m) =
      some (.num .fp32 ((((leaves T).map (prodF Lg M₀ c ⟨o, ho⟩)).sum : 𝕜) : ExtReal 𝕜)) := by
  rw [envV_epi Lg M₀ c i s 2 m (Or.inl rfl)]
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
    rw [if_neg (by omega), if_pos (by simp), stwV_eq Lg M₀ c _ hl, Option.bind_some]
    have hh : (GemmEpiTab.ldA i.val s + 4 * (m - 2)) % 8 / 4 < 2 := by omega
    rcases Nat.lt_or_ge ((GemmEpiTab.ldA i.val s + 4 * (m - 2)) % 8 / 4) 1 with hh0 | hh1
    · have : (GemmEpiTab.ldA i.val s + 4 * (m - 2)) % 8 / 4 = 0 := by omega
      rw [this]; simp [Val.partAt]
    · have : (GemmEpiTab.ldA i.val s + 4 * (m - 2)) % 8 / 4 = 1 := by omega
      rw [this]; simp [Val.partAt]
  · cases hsrc

theorem foldl_add_sum {f : Nat → 𝕜} : ∀ (l : List Nat) (a : 𝕜), l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [foldl_add_sum l]; ring

theorem rowT_get {s n w : Nat} (hs : mmaSites.idxOf s < 32) (hn : n < 4) (hw : w < 4) :
    (rowT.getD (kIdx s n) []).getD w (0, 0, 0) = (RAf s n w, RBf s n w, boF s n) := by
  have h : rowT = (List.range 128).map fun ki => (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
      RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w, boF (mmaSites.getD (ki % 32) 0) (ki / 32)) := by
    simpa [rowTOK] using rowTOK_ok
  have hk : kIdx s n < 128 := by simp only [kIdx]; omega
  have hlen : mmaSites.length = 32 := by decide
  have hm : mmaSites[kIdx s n % 32]?.getD 0 = s := by
    have : kIdx s n % 32 = mmaSites.idxOf s := by simp only [kIdx]; omega
    rw [this, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_idxOf]
  have hn' : kIdx s n / 32 = n := by simp only [kIdx]; omega
  rw [h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, List.getElem?_range hw, hm, hn']

/-- A product leaf of writer `o`: row `r` of A against row `cc` of B over its k-chunk. -/
theorem leaf_prod (o : Fin 128) {v : Var} {r cc ch : Nat} (h : leafRC o.val v = some (r, cc, ch)) :
    prodF Lg M₀ c o v = ((List.range 16).map fun k => Aval M₀ r (16 * ch + k) * Bval M₀ cc (16 * ch + k)).sum := by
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
      rw [prod_eq Lg M₀ c o hl hj, foldl_add_sum, zero_add, MmaShape.cAt_spec _ (by omega) _ hj]
  | _ => simp [leafRC] at h

theorem sum_flatMap' {α : Type} (f : α → List 𝕜) : ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => by simp
  | a :: l => by simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, sum_flatMap' f l]

/-- The product: row `r` of A against row `cc` of B over all 256 columns, exactly. -/
def Cval (r cc : Nat) : 𝕜 := ((List.range 256).map fun k => Aval M₀ r k * Bval M₀ cc k).sum

set_option maxRecDepth 100000 in
theorem range256 : List.range 256 = (List.range 16).flatMap fun ch => (List.range 16).map (16 * ch + ·) := by
  decide +kernel

theorem perm16 {l : List Nat} (hlen : l.length = 16) (hc : ∀ ch < 16, l.count ch = 1) : l.Perm (List.range 16) := by
  have hsub : (List.range 16).Subperm l := by
    rw [List.subperm_ext_iff]
    intro x hx
    have hx16 := List.mem_range.mp hx
    rw [List.count_eq_one_of_mem (List.nodup_range) hx, hc x hx16]
  exact (hsub.perm_of_length_le (by simp [hlen])).symm

/-- An output column: its tree's sum is `Cval r cc`. -/
theorem cell_sum {t s m r cc : Nat} (h : cellOK t s m r cc = true) {o : Nat} {T : SymTerm}
    (hsrc : srcTree t s m = some (o, T)) (ho : o < 128) :
    ((leaves T).map (prodF Lg M₀ c ⟨o, ho⟩)).sum = Cval M₀ r cc := by
  simp only [cellOK, hsrc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hlen⟩, hall⟩, hcnt⟩ := h
  let ch : Var → Nat := fun v => ((leafRC o v).map (·.2.2)).getD 99
  let G : Nat → 𝕜 := fun c' => ((List.range 16).map fun k => Aval M₀ r (16 * c' + k) * Bval M₀ cc (16 * c' + k)).sum
  have hpt : ∀ v ∈ leaves T, prodF Lg M₀ c ⟨o, ho⟩ v = G (ch v) := by
    intro v hv
    have := hall v hv
    rcases hrc : leafRC o v with _ | ⟨ra, rb, c'⟩
    · rw [hrc] at this; cases this
    rw [hrc] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [leaf_prod Lg M₀ c ⟨o, ho⟩ hrc]
    simp [ch, G, hrc]
  rw [List.map_congr_left hpt, show (fun a => G (ch a)) = G ∘ ch from rfl, ← List.map_map]
  have hperm : ((leaves T).map ch).Perm (List.range 16) :=
    perm16 (by simpa using hlen) (fun c' hc' => by simpa [ch] using hcnt c' (List.mem_range.mpr hc'))
  rw [(hperm.map G).sum_eq, Cval, range256, List.map_flatMap, sum_flatMap']
  simp [G, List.map_map, Function.comp_def]

theorem srcTree_o {t s m o : Nat} {T : SymTerm} (h : srcTree t s m = some (o, T)) : o < 128 := by
  unfold srcTree at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact Nat.mod_lt _ (by omega)
  · cases h

theorem ldVar_eq {t : SymTerm} {s m : Nat} (h : ldVar t = some (s, m)) :
    ∃ md : FMods, md.sat = false ∧
      t = .app1 (.cvtData none md (.flt .bf16) (.flt .f32) .w16 .w32) (.var (.warpValue s 2 m)) := by
  unfold ldVar at h
  split at h
  · rename_i md s' m'
    split_ifs at h with hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨md, by simpa using hs, rfl⟩
  · cases h

theorem valVars_eq {v : SymTerm} {s1 m1 s2 m2 : Nat} (h : valVars v = some ((s1, m1), (s2, m2))) :
    ∃ a b, v = .app2 (.pack .b32) a b ∧ ldVar a = some (s1, m1) ∧ ldVar b = some (s2, m2) := by
  unfold valVars at h
  split at h
  · rename_i a b
    split at h
    · rename_i x y hx hy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, b, rfl, hx, hy⟩
    · cases h
  · cases h

/-- An output half: the bf16 of its column's sum. -/
theorem half_val (i : Fin 128) {t : SymTerm} {s m r cc : Nat} (hv : ldVar t = some (s, m))
    (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6) (hc : cellOK i.val s m r cc = true) :
    t.evalVal (envV Lg M₀ c i) M₀ = some (.num .bf16 ((Cval M₀ r cc : 𝕜) : ExtReal 𝕜)) := by
  obtain ⟨md, hmd, rfl⟩ := ldVar_eq hv
  have hc' := hc
  simp only [cellOK] at hc'
  rcases hsrc : srcTree i.val s m with _ | ⟨o, T⟩
  · rw [hsrc] at hc'; cases hc'
  have ho := srcTree_o hsrc
  have hl := load_val Lg M₀ c i h1 h2 h3 h4 hsrc ho
  rw [cell_sum Lg M₀ c hc hsrc ho] at hl
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hl, Option.bind_some]
  rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn1.evalVal_cvtData_flt_nosat M₀ md hmd .bf16 .f32 rfl rfl rfl rfl]
  simp [FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]

set_option maxRecDepth 100000 in
/-- Every output write is one of `wrLit`. -/
theorem in_wrLit {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} (h : sw ∈ writesAt iex decAll gemmS k) :
    (sw.addr, sw.val) ∈ wrLit := by
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, hm⟩ := write_out h
  have hok : (wrLit.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLit (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val) = true := by
    have h0 := wrLitOK_ok
    unfold wrLitOK at h0
    rw [h1, h2, h3, h4] at h0
    exact h0
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hm
  have hq' : q < wrLit.length := by omega
  have := hall (wrLit[q], (l1 ++ l2 ++ l3 ++ l4)[q]) (List.mem_iff_getElem.mpr ⟨q, by simp only [List.length_zip]; omega, by simp⟩)
  simp only [Bool.and_eq_true, symTermEq_iff] at this
  rw [← this.1, ← this.2]
  exact List.getElem_mem hq'

theorem outPart_all (a : Nat) (ha : a < 8) : outPart a = true := by
  interval_cases a
  exacts [outPart_0, outPart_1, outPart_2, outPart_3, outPart_4, outPart_5, outPart_6, outPart_7]

/-- An output write of thread `i`: its cell is row `r`, columns `cc` and `cc + 1` of C, and it
writes the two columns' sums, as bf16. -/
theorem out_val (i : Fin 128) {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} (hsw : sw ∈ Sol.Tc.GemmInstr.W_all i)
    {a : Nat} (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧ (a : ℤ) = cB + 2 * (64 * r + cc) ∧
      sw.val.evalVal (envV Lg M₀ c i) M₀ =
        some (.pair (.num .bf16 ((Cval M₀ r cc : 𝕜) : ExtReal 𝕜)) (.num .bf16 ((Cval M₀ r (cc + 1) : 𝕜) : ExtReal 𝕜))) := by
  obtain ⟨k, hk⟩ := Sol.Tc.GemmInstr.hWc_ok i sw hsw
  have hmem := in_wrLit hk
  obtain ⟨-, -, hT, hall⟩ := out_facts hk
  obtain ⟨x, hx, hx1, hx2, hx3⟩ := hall i.val i.isLt
  obtain ⟨-, ha, -⟩ := hr
  rw [evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hT, hx] at ha
  simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at ha
  have hp := List.all_eq_true.mp (outPart_all (i.val / 16) (by omega)) _ hmem
  simp only at hp
  split at hp
  · rename_i s1 m1 s2 m2 hvv
    have ht := List.all_eq_true.mp hp i.val (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp only [hx, Option.getD_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨heven, hc1⟩, hc2⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
    have hcB : cB = 69632 := rfl
    rw [hcB] at hx1 hx2 heven hc1 hc2 ⊢
    refine ⟨(x - 69632).toNat / 2 / 64, (x - 69632).toNat / 2 % 64, by omega, by omega, by omega, by omega, ?_⟩
    obtain ⟨ta, tb, hv, hta, htb⟩ := valVars_eq hvv
    rw [hv]
    simp only [SymTerm.evalVal, Option.bind_eq_bind]
    rw [half_val Lg M₀ c i hta b1 b2 b3 b4 hc1, Option.bind_some, half_val Lg M₀ c i htb b5 b6 b7 b8 hc2,
      Option.bind_some, pack_num]
  · cases hp

theorem wrAt_writes {m : Nat} {l : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} (h : wrAt' m = some l) :
    writesAt iex decAll gemmS (3200 + m) = l := by
  unfold wrAt' at h
  unfold writesAt
  rw [Sol.Tc.GemmFoot.gemmS_late]
  rcases hcs : cstepN Sol.Tc.Gemm.body iex decAll m (ck 16) with _ | c'
  · simp only [hcs] at h; cases h
  simp only [hcs] at h
  simp only [Option.bind_some]
  rcases hd : cdecode Sol.Tc.Gemm.body c' with _ | s
  · simp only [hd] at h; cases h
  simp only [hd, Option.bind_some] at h ⊢
  rcases ht : tstep iex decAll s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact h

set_option maxRecDepth 100000 in
/-- Each of `wrLit` is a write some step of the trace records. -/
theorem of_wrLit {p : SymTerm × SymTerm} (hp : p ∈ wrLit) :
    ∃ k sw, sw ∈ writesAt iex decAll gemmS k ∧ k < 3277 ∧ sw.addr = p.1 ∧ sw.val = p.2 := by
  have hok := wrAtOK_ok
  unfold wrAtOK at hok
  rcases h1 : wrAt' 8 with _ | l1 <;> rcases h2 : wrAt' 31 with _ | l2 <;>
    rcases h3 : wrAt' 54 with _ | l3 <;> rcases h4 : wrAt' 74 with _ | l4 <;>
    simp only [h1, h2, h3, h4, Bool.false_eq_true] at hok
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hp
  have := hall (wrLit[q], (l1 ++ l2 ++ l3 ++ l4)[q]'(by omega))
    (List.mem_iff_getElem.mpr ⟨q, by simp only [List.length_zip]; omega, by simp⟩)
  simp only [Bool.and_eq_true, symTermEq_iff] at this
  have hm : (l1 ++ l2 ++ l3 ++ l4)[q]'(by omega) ∈ l1 ++ l2 ++ l3 ++ l4 := List.getElem_mem _
  generalize (l1 ++ l2 ++ l3 ++ l4)[q]'(by omega) = sw at hm this
  simp only [List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · rw [← wrAt_writes h1] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩
  · rw [← wrAt_writes h2] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩
  · rw [← wrAt_writes h3] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩
  · rw [← wrAt_writes h4] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩

/-- Every 4-byte cell of the C tile is written by some thread. -/
theorem cover (r cc : Nat) (hr : r < 64) (hcc : cc < 64) (he : cc % 2 = 0) :
    ∃ (i : Fin 128) (sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite), sw ∈ Sol.Tc.GemmInstr.W_all i ∧
      sw.RunsAt (envV Lg M₀ c i) M₀ (cB.toNat + 2 * (64 * r + cc)) := by
  have hok := coverOK_ok
  simp only [coverOK, beq_iff_eq] at hok
  have hin : cB.toNat + 2 * (64 * r + cc) ∈ outAddrs := by
    rw [← (msort_perm 12 outAddrs).mem_iff, hok]
    exact List.mem_map.mpr ⟨(64 * r + cc) / 2, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp hin
  obtain ⟨t, htr, hta⟩ := List.mem_map.mp ht
  have ht128 := List.mem_range.mp htr
  obtain ⟨k, sw, hk, hk3, ha, -⟩ := of_wrLit hp
  obtain ⟨hw, hg, hT, hall⟩ := out_facts hk
  obtain ⟨x, hx, hx1, -, hx3⟩ := hall t ht128
  refine ⟨⟨t, ht128⟩, sw, Sol.Tc.GemmInstr.hW_ok _ k sw hk, ?_, ?_, ?_⟩
  · rw [hg]; rfl
  · rw [evalVal_of_isTidOnly (envV_tid Lg M₀ c ⟨t, ht128⟩) hT]
    rw [← ha, hx] at hta
    simp only [Option.getD_some] at hta
    have h0 : (0 : ℤ) ≤ x := le_trans (by decide) hx1
    have hxe : x = ((cB.toNat + 2 * (64 * r + cc) : Nat) : ℤ) := by rw [← hta, Int.toNat_of_nonneg h0]
    show Option.map Val.int (evalTidOnly t sw.addr) = _
    rw [hx, hxe]; rfl
  · rw [hw]
    simp only [Width.bytes]
    have hcB : cB.toNat = 69632 := rfl
    omega

omit c in
/-- The GEMM launch computes `C = A·Bᵀ` for its 64×64 tile, `K = 256`: once every thread has
finished, the 4-byte cell of the C tile at row `r`, columns `cc` and `cc + 1`, holds the pair of
bf16 values `Cval r cc` and `Cval r (cc + 1)`: row `r` of A against rows `cc` and `cc + 1` of B,
summed over the 256 columns, in the exact arithmetic of TensorLean's semantics. Hypotheses: the fixed launch (`FixedLaunch`), and of
global memory at launch: 16-bit loads fit 16 bits, the copies' source cells (all of A and B) hold
finite bf16 values, cells are
disjoint and at most 8 bytes, and no cell straddles the C tile's start. -/
theorem gemm_correct (hF : Sol.Tc.GemmLaunch.FixedLaunch Lg)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ o q c, o < 128 → q ∈ cpaPos → c < 8 →
      ∃ r : 𝕜, M₀.load (srcN o q + 2 * c) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) < cB → (y : ℤ) + cl.w.bytes ≤ cB)
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init Sol.Tc.Gemm.body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ r cc : Nat, r < 64 → cc < 64 → cc % 2 = 0 →
      g_f.global.rd (cB.toNat + 2 * (64 * r + cc)) = some ⟨.w32, .pair (.num .bf16 ((Cval M₀ r cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((Cval M₀ r (cc + 1) : 𝕜) : ExtReal 𝕜))⟩ := by
  intro r cc hr hcc he
  have hsz : 0 < Lg.nctaid.size := by rw [Sol.Tc.GemmLaunch.nctaid_size hF]; omega
  let c0 : Fin Lg.nctaid.size := ⟨0, hsz⟩
  obtain ⟨i, sw, hsw, hrun0⟩ := cover Lg M₀ c0 r cc hr hcc he
  obtain ⟨-, hw, -⟩ := gemm_grid hF hM16 hMb hdisj hle8 hcut regs hrun hfin
  obtain ⟨c', i', sw', v, hsw', hwd, hrun', hrd, hag⟩ := hw c0 i sw _ hsw hrun0
  obtain ⟨hw32, -, -, -⟩ := runs_at hsw hrun0
  obtain ⟨r', cc', hr', hcc', he', ha', hval⟩ := out_val Lg M₀ c' i' hsw' hrun'
  have hcB : cB.toNat = 69632 := rfl
  have hcB' : cB = 69632 := rfl
  rw [hcB'] at ha'
  rw [show Int.toNat 69632 = 69632 from rfl] at ha'
  push_cast at ha'
  have h1 : r' = r := by omega
  have h2 : cc' = cc := by omega
  subst h1 h2
  rw [hw32] at hrd hag
  rw [hrd, (hag _ hval).eq_of_pair]

end Sol.Tc.GemmOut
