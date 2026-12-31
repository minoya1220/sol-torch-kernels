import Sol.Tc.GemmGridG
import Sol.Tc.GemmFragG
import Sol.Tc.GemmOutTabG
import Sol.Tc.GemmCoverG

/-! # The GEMM's function

Each output write stores, for its row `r` and columns `cc`, `cc + 1`, the bf16 of the exact sums of
row `r` of A against rows `cc` and `cc + 1` of B (`out_val`); every cell of the C tile is written
(`cover`); with the grid theorem, the final memory holds those values (`gemm_correct_all`). -/

namespace Sol.Tc.GemmOutG
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmAddrG Sol.Tc.GemmEnvG Sol.Tc.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.GemmFragG Sol.Tc.GemmGridG
open Sol.Tc.Poly (pev eval InB sub add scale mul atom const)
open Checks

variable [GK] [Checks]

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
    have hh : (GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4 < 2 := by omega
    rcases Nat.lt_or_ge ((GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4) 1 with hh0 | hh1
    · have : (GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4 = 0 := by omega
      rw [this]; simp [Val.partAt]
    · have : (GemmEpiTabG.ldA i.val s + 4 * (m - 2)) % 8 / 4 = 1 := by omega
      rw [this]; simp [Val.partAt]
  · cases hsrc

theorem foldl_add_sum {f : Nat → 𝕜} : ∀ (l : List Nat) (a : 𝕜), l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [foldl_add_sum l]; ring

theorem rowT_get {s n w : Nat} (hs : mmaSites.idxOf s < 32) (hn : n < nT) (hw : w < 4) :
    (rowTG.getD (kIdx s n) []).getD w (0, 0, 0) = (RAf s n w, RBf s n w, boF s n) := by
  have h : rowTG = (List.range (32 * nT)).map fun ki => (List.range 4).map fun w => (RAf (mmaSites.getD (ki % 32) 0) (ki / 32) w,
      RBf (mmaSites.getD (ki % 32) 0) (ki / 32) w, boF (mmaSites.getD (ki % 32) 0) (ki / 32)) := by
    simpa [rowTOK] using rowTOK_ok
  have hk : kIdx s n < (32 * nT) := by simp only [kIdx]; omega
  have hlen : mmaSites.length = 32 := mmaSites_len
  have hm : mmaSites[kIdx s n % 32]?.getD 0 = s := by
    have : kIdx s n % 32 = mmaSites.idxOf s := by simp only [kIdx]; omega
    rw [this, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_idxOf]
  have hn' : kIdx s n / 32 = n := by simp only [kIdx]; omega
  rw [h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, List.getElem?_range hw, hm, hn']

/-- A product leaf of writer `o`: row `r` of the CTA's A tile against row `cc` of its B tile over
its k-chunk. -/
theorem leaf_prod (ha : InB Bd (aOf Lg c)) (o : Fin 128) {v : Var} {r cc ch : Nat}
    (h : leafRC o.val v = some (r, cc, ch)) :
    prodF Lg M₀ c o v = ((List.range 16).map fun k => Aval M₀ (aBase (aOf Lg c)) r (16 * ch + k) *
      Bval M₀ (bBase (aOf Lg c)) cc (16 * ch + k)).sum := by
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
      rw [prod_eq Lg M₀ c ha o hl hj, foldl_add_sum, zero_add, MmaShape.cAt_spec _ (by omega) _ hj]
  | _ => simp [leafRC] at h

theorem sum_flatMap' {α : Type} (f : α → List 𝕜) : ∀ l : List α, (l.flatMap f).sum = (l.map fun a => (f a).sum).sum
  | [] => by simp
  | a :: l => by simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, sum_flatMap' f l]

/-- The CTA's product: row `r` of its A tile against row `cc` of its B tile over all (64 * nT) columns,
exactly. -/
def CvalT (r cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => Aval M₀ (aBase (aOf Lg c)) r k * Bval M₀ (bBase (aOf Lg c)) cc k).sum

theorem perm16 {l : List Nat} (hlen : l.length = (4 * nT)) (hc : ∀ ch < (4 * nT), l.count ch = 1) : l.Perm (List.range (4 * nT)) := by
  have hsub : (List.range (4 * nT)).Subperm l := by
    rw [List.subperm_ext_iff]
    intro x hx
    have hx16 := List.mem_range.mp hx
    rw [List.count_eq_one_of_mem (List.nodup_range) hx, hc x hx16]
  exact (hsub.perm_of_length_le (by simp [hlen])).symm

/-- An output column: its tree's sum is `Cval r cc`. -/
theorem cell_sum (ha : InB Bd (aOf Lg c)) {t s m r cc : Nat} (h : cellOK t s m r cc = true) {o : Nat} {T : SymTerm}
    (hsrc : srcTree t s m = some (o, T)) (ho : o < 128) :
    ((leaves T).map (prodF Lg M₀ c ⟨o, ho⟩)).sum = CvalT Lg M₀ c r cc := by
  simp only [cellOK, hsrc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hlen⟩, hall⟩, hcnt⟩ := h
  let ch : Var → Nat := fun v => ((leafRC o v).map (·.2.2)).getD 99
  let G : Nat → 𝕜 := fun c' => ((List.range 16).map fun k => Aval M₀ (aBase (aOf Lg c)) r (16 * c' + k) *
    Bval M₀ (bBase (aOf Lg c)) cc (16 * c' + k)).sum
  have hpt : ∀ v ∈ leaves T, prodF Lg M₀ c ⟨o, ho⟩ v = G (ch v) := by
    intro v hv
    have := hall v hv
    rcases hrc : leafRC o v with _ | ⟨ra, rb, c'⟩
    · rw [hrc] at this; cases this
    rw [hrc] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [leaf_prod Lg M₀ c ha ⟨o, ho⟩ hrc]
    simp [ch, G, hrc]
  rw [List.map_congr_left hpt, show (fun a => G (ch a)) = G ∘ ch from rfl, ← List.map_map]
  have hperm : ((leaves T).map ch).Perm (List.range (4 * nT)) :=
    perm16 (by simpa using hlen) (fun c' hc' => by simpa [ch] using hcnt c' (List.mem_range.mpr hc'))
  rw [(hperm.map G).sum_eq, CvalT, range256, List.map_flatMap, sum_flatMap']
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
theorem half_val (ha : InB Bd (aOf Lg c)) (i : Fin 128) {t : SymTerm} {s m r cc : Nat} (hv : ldVar t = some (s, m))
    (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6) (hc : cellOK i.val s m r cc = true) :
    t.evalVal (envV Lg M₀ c i) M₀ = some (.num .bf16 ((CvalT Lg M₀ c r cc : 𝕜) : ExtReal 𝕜)) := by
  obtain ⟨md, hmd, rfl⟩ := ldVar_eq hv
  have hc' := hc
  simp only [cellOK] at hc'
  rcases hsrc : srcTree i.val s m with _ | ⟨o, T⟩
  · rw [hsrc] at hc'; cases hc'
  have ho := srcTree_o hsrc
  have hl := load_val Lg M₀ c i h1 h2 h3 h4 hsrc ho
  rw [cell_sum Lg M₀ c ha hc hsrc ho] at hl
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hl, Option.bind_some]
  rw [PtxSem.Symbolic.Reconstruct.Bridge.Fn1.evalVal_cvtData_flt_nosat M₀ md hmd .bf16 .f32 rfl rfl rfl rfl]
  simp [FP.scalar, FTy.packed, FTy.fmt, FP.ofVal]

set_option maxRecDepth 100000 in
/-- Every output write is one of `wrLitG`. -/
theorem in_wrLit {k : Nat} {sw : PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} (h : sw ∈ writesAt iex decAllG gemmS k) :
    (sw.addr, sw.val) ∈ wrLitG := by
  obtain ⟨l1, l2, l3, l4, h1, h2, h3, h4, hm⟩ := write_out h
  have hok : (wrLitG.length == (l1 ++ l2 ++ l3 ++ l4).length &&
      (List.zip wrLitG (l1 ++ l2 ++ l3 ++ l4)).all fun (p, w) => symTermEq p.1 w.addr && symTermEq p.2 w.val) = true := by
    have h0 := wrLitOK_ok
    unfold wrLitOK at h0
    rw [h1, h2, h3, h4] at h0
    exact h0
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hm
  have hq' : q < wrLitG.length := by omega
  have := hall (wrLitG[q], (l1 ++ l2 ++ l3 ++ l4)[q]) (List.mem_iff_getElem.mpr ⟨q, by simp only [List.length_zip]; omega, by simp⟩)
  simp only [Bool.and_eq_true, symTermEq_iff] at this
  rw [← this.1, ← this.2]
  exact List.getElem_mem hq'

theorem outPart_all (a : Nat) (ha : a < 8) : outPart a = true := outPart_ok a ha

/-! ## Addresses and values at the launch -/

section
variable {Lg M₀}
variable {pA pB pC : Nat}
open Sol.Tc.GemmLaunchG Sol.Tc.GemmInstrG PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.GridBridge

theorem wrAt_writes {j : Nat} (hj : j ≤ 964) {l : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite} (h : wrAt' j = some l) :
    writesAt iex decAllG gemmS (578 * nT + j) = l := by
  unfold wrAt' at h
  unfold writesAt
  rw [Sol.Tc.GemmFootG.gemmS_late hj]
  rcases hcs : cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200)) with _ | c'
  · simp only [hcs] at h; cases h
  simp only [hcs] at h
  simp only [Option.bind_some]
  rcases hd : cdecode Sol.Tc.Gemm.body c' with _ | s
  · simp only [hd] at h; cases h
  simp only [hd, Option.bind_some] at h ⊢
  rcases ht : tstep iex decAllG s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only [Option.map_some, Option.some.injEq] at h
  exact h

set_option maxRecDepth 100000 in
/-- Each of `wrLitG` is a write some step of the trace records. -/
theorem of_wrLit {p : SymTerm × SymTerm} (hp : p ∈ wrLitG) :
    ∃ k sw, sw ∈ writesAt iex decAllG gemmS k ∧ k < (578 * nT + 965) ∧ sw.addr = p.1 ∧ sw.val = p.2 := by
  have hok := wrAtOK_ok
  unfold wrAtOK at hok
  rcases h1 : wrAt' 896 with _ | l1 <;> rcases h2 : wrAt' 919 with _ | l2 <;>
    rcases h3 : wrAt' 942 with _ | l3 <;> rcases h4 : wrAt' 962 with _ | l4 <;>
    simp only [h1, h2, h3, h4, Bool.false_eq_true] at hok
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall⟩ := hok
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hp
  have := hall (wrLitG[q], (l1 ++ l2 ++ l3 ++ l4)[q]'(by omega))
    (List.mem_iff_getElem.mpr ⟨q, by simp only [List.length_zip]; omega, by simp⟩)
  simp only [Bool.and_eq_true, symTermEq_iff] at this
  have hm : (l1 ++ l2 ++ l3 ++ l4)[q]'(by omega) ∈ l1 ++ l2 ++ l3 ++ l4 := List.getElem_mem _
  generalize (l1 ++ l2 ++ l3 ++ l4)[q]'(by omega) = sw at hm this
  simp only [List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · rw [← wrAt_writes (by decide) h1] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩
  · rw [← wrAt_writes (by decide) h2] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩
  · rw [← wrAt_writes (by decide) h3] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩
  · rw [← wrAt_writes (by decide) h4] at hm; exact ⟨_, _, hm, by omega, this.1.symm, this.2.symm⟩

/-- C's element at global row `R`, column `Cc`: row `R` of A against row `Cc` of B over the (64 * nT)
columns, exactly. A is row-major `M × (64 * nT)` at `pA`, B row-major `N × (64 * nT)` at `pB`. -/
def CvalG (M₀ : Mem 𝕜) (pA pB R Cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => bfR M₀ (pA + 2 * ((64 * nT) * R + k)) * bfR M₀ (pB + 2 * ((64 * nT) * Cc + k))).sum

variable (hF : LaunchG Lg pA pB pC)
include hF

omit hF in
theorem cx_eq (c : Fin Lg.nctaid.size) : aOf Lg c 0 = (Lg.nctaid.pos c.val).x := rfl
omit hF in

theorem cy_eq (c : Fin Lg.nctaid.size) : aOf Lg c 1 = (Lg.nctaid.pos c.val).y := rfl
omit hF in

theorem cz_eq (c : Fin Lg.nctaid.size) : aOf Lg c 7 = (Lg.nctaid.pos c.val).z := rfl

theorem aBase_eq (c : Fin Lg.nctaid.size) :
    aBase (aOf Lg c) = pA + (8192 * nT) * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).x) := by
  have h4 := eval_a4 hF c
  simp only [Sol.Tc.Poly.eval_atom] at h4
  have hx := cx_eq (Lg := Lg) c
  have hz := cz_eq (Lg := Lg) c
  simp only [aBase, baseAP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_mul, eval_mP hF c, hz, hx]
  have e : ∀ z : Int, ∀ n : Nat, z = n → z.toNat = n := by omega
  apply e
  push_cast
  linear_combination h4

theorem bBase_eq (c : Fin Lg.nctaid.size) :
    bBase (aOf Lg c) = pB + (8192 * nT) * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z + (Lg.nctaid.pos c.val).y) := by
  have h5 := eval_a5 hF c
  simp only [Sol.Tc.Poly.eval_atom] at h5
  have hy := cy_eq (Lg := Lg) c
  have hz := cz_eq (Lg := Lg) c
  simp only [bBase, baseBP, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_mul, eval_nP hF c, hz, hy]
  have e : ∀ z : Int, ∀ n : Nat, z = n → z.toNat = n := by omega
  apply e
  push_cast
  linear_combination h5

/-- The CTA's product is C's element at its tile's row and column, in its batch: A's and B's batches
are stacked, `64 m` and `64 n` rows each. -/
theorem CvalT_eq (c : Fin Lg.nctaid.size) (r cc : Nat) :
    CvalT Lg M₀ c r cc = CvalG M₀ pA pB (64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r))
      (64 * (Lg.nctaid.y * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).y + cc)) := by
  simp only [CvalT, CvalG, Aval, Bval, aBase_eq hF, bBase_eq hF]
  congr 1
  apply List.map_congr_left
  intro k _
  congr 2 <;> ring

/-- The C cell of CTA `c` at tile row `r`, column `cc`. -/
abbrev cAddr (Lg : Launch 𝕜) (pC : Nat) (c : Fin Lg.nctaid.size) (r cc : Nat) : Nat :=
  pC + 2 * (64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * (Lg.nctaid.pos c.val).z) + (64 * (Lg.nctaid.pos c.val).x + r)) +
    (64 * (Lg.nctaid.pos c.val).y + cc))

/-- `outP r cc` at CTA `c`: C's cell at row `64 m cz + 64 cx + r`, column `64 cy + cc`. -/
theorem outP_eval (c : Fin Lg.nctaid.size) (r cc : Nat) :
    eval (aOf Lg c) (outP r cc) = (cAddr Lg pC c r cc : ℤ) := by
  have h6 := eval_a6 hF c
  have hn := eval_nP hF c
  have hm := eval_mP hF c
  simp only [Sol.Tc.Poly.eval_atom] at h6
  have hx := cx_eq (Lg := Lg) c
  have hy := cy_eq (Lg := Lg) c
  have hz := cz_eq (Lg := Lg) c
  simp only [outP, cAddr, Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom,
    Sol.Tc.Poly.eval_const, hn, hm]
  push_cast
  linear_combination h6 + 8192 * (Lg.nctaid.y : ℤ) * hx + 128 * hy +
    8192 * (Lg.nctaid.x : ℤ) * (Lg.nctaid.y : ℤ) * hz

omit hF in
theorem eval_of_sub_nil {a : Nat → Int} {p q : Sol.Tc.Poly.Poly} (h : sub p q = []) : eval a p = eval a q := by
  have := congrArg (eval a) h
  rw [Sol.Tc.Poly.eval_sub, Sol.Tc.Poly.eval_nil] at this
  omega

/-- An output write of thread `i` of CTA `c`: its cell is C's row `64 cx + r`, columns `64 cy + cc`
and `64 cy + cc + 1`, and it writes those two elements' sums, as bf16. -/
theorem out_val (c : Fin Lg.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_all i)
    {a : Nat} (hr : sw.RunsAt (envV Lg M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧
      a = cAddr Lg pC c r cc ∧
      sw.val.evalVal (envV Lg M₀ c i) M₀ =
        some (.pair (.num .bf16 ((CvalT Lg M₀ c r cc : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalT Lg M₀ c r (cc + 1) : 𝕜) : ExtReal 𝕜))) := by
  have hA := inB_ok hF c
  obtain ⟨k, hk⟩ := hWc_ok i sw hsw
  have hmem := in_wrLit hk
  obtain ⟨-, ha, -⟩ := hr
  have hp := List.all_eq_true.mp (outPart_all (i.val / 16) (by omega)) _ hmem
  simp only at hp
  split at hp
  · rename_i s1 m1 s2 m2 hvv
    have ht := List.all_eq_true.mp hp i.val (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    try simp only at ht
    split at ht
    · rename_i p hpv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨⟨⟨hsub, hr64⟩, heven⟩, hc1⟩, hc2⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
      generalize hrc : decRC p = rc at hsub hr64 heven hc1 hc2
      obtain ⟨r, cc⟩ := rc
      have hcc : cc < 64 := by
        have : cc = (decRC p).2 := by rw [hrc]
        rw [this]; simp only [decRC]; omega
      rw [evalV_of (conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val hA) _ hpv)] at ha
      simp only [Option.some.injEq, Val.int.injEq] at ha
      rw [eval_of_sub_nil hsub, outP_eval hF c] at ha
      refine ⟨r, cc, hr64, by omega, heven, by exact_mod_cast ha.symm, ?_⟩
      obtain ⟨ta, tb, hv, hta, htb⟩ := valVars_eq hvv
      rw [hv]
      simp only [SymTerm.evalVal, Option.bind_eq_bind]
      rw [half_val Lg M₀ c hA i hta b1 b2 b3 b4 hc1, Option.bind_some, half_val Lg M₀ c hA i htb b5 b6 b7 b8 hc2,
        Option.bind_some, pack_num]
    · cases ht
  · cases hp

/-- Every 4-byte cell of CTA `c`'s C tile is written by some thread. -/
theorem cover (c : Fin Lg.nctaid.size) (r cc : Nat) (hr : r < 64) (hcc : cc < 64) (he : cc % 2 = 0) :
    ∃ (i : Fin 128) (sw : SymGlobalWrite), sw ∈ W_all i ∧
      sw.RunsAt (envV Lg M₀ c i) M₀ (cAddr Lg pC c r cc) := by
  have hA := inB_ok hF c
  have hok := coverOK_ok
  simp only [coverOK, beq_iff_eq] at hok
  have hin : 64 * r + cc ∈ outCodes := by
    rw [← (msort_perm 12 outCodes).mem_iff, hok]
    exact List.mem_map.mpr ⟨(64 * r + cc) / 2, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨pr, hpr, ht⟩ := List.mem_flatMap.mp hin
  obtain ⟨t, htr, hta⟩ := List.mem_map.mp ht
  have ht128 := List.mem_range.mp htr
  obtain ⟨k, sw, hk, hk3, ha, hva⟩ := of_wrLit hpr
  obtain ⟨hw, hg, -⟩ := out_facts hk
  have hp := List.all_eq_true.mp (outPart_all (t / 16) (by omega)) _ hpr
  rcases pr with ⟨ad, vv⟩
  simp only at hp hta ha hva
  rw [← ha, ← hva] at hp
  rw [← ha] at hta
  split at hp
  · rename_i s1 m1 s2 m2 hvv
    have ht' := List.all_eq_true.mp hp t (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    try simp only at ht'
    split at ht'
    · rename_i p hpv
      simp only [hpv] at hta
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht'
      obtain ⟨⟨⟨⟨⟨hsub, hr64⟩, heven⟩, -⟩, -⟩, -⟩ := ht'
      have hc2 : (decRC p).2 < 64 := by simp only [decRC]; omega
      have h1 : (decRC p).1 = r := by omega
      have h2 : (decRC p).2 = cc := by omega
      rw [h1, h2] at hsub
      refine ⟨⟨t, ht128⟩, sw, hW_ok _ k sw hk, ?_, ?_, ?_⟩
      · rw [hg]; rfl
      · rw [evalV_of (conc_ok hF M₀ c ⟨t, ht128⟩) (Sol.Tc.Poly.pev_sound (good_CT t hA) _ hpv),
          eval_of_sub_nil hsub, outP_eval hF c]
      · rw [hw]
        simp only [Width.bytes, cAddr, Nat.mul_assoc 64]
        have := hF.pC16
        omega
    · cases ht'
  · cases hp

omit hF in
/-- The read cells of CTA `c`'s copies hold finite bf16 values when all of A and B do. -/
theorem hMb_of (hF : LaunchG Lg pA pB pC)
    (hA : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pA + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pB + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (c : Fin Lg.nctaid.size) (o q cc : Nat) (ho : o < 128) (hq : q ∈ cpaPos) (hcc : cc < 8) :
    ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)) := by
  have hal := src_al (inB_ok hF c) ho hq
  obtain ⟨-, hrg⟩ := reads_in hF (c := c) (i := ⟨o, ho⟩) (a := srcN (aOf Lg c) o q + 2 * cc) (w := .w16)
    ⟨rfl, q, hq, cc, hcc, rfl⟩
  have h16A := hF.pA16; have h16B := hF.pB16
  simp only [mul_assoc] at hrg
  have hev : (srcN (aOf Lg c) o q + 2 * cc) % 2 = 0 := by omega
  generalize srcN (aOf Lg c) o q + 2 * cc = x at hrg hev
  rcases hrg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : x = pA + 2 * ((64 * nT) * ((x - pA) / 2 / (64 * nT)) + (x - pA) / 2 % (64 * nT)) := by
      have := Nat.div_add_mod ((x - pA) / 2) (64 * nT); omega
    rw [hx]
    exact hA _ _ (Nat.div_lt_of_lt_mul (by
      rw [show 64 * nT * (64 * (Lg.nctaid.x * Lg.nctaid.z)) = 4096 * (nT * (Lg.nctaid.x * Lg.nctaid.z)) by ring]
      have h2n : x + 2 ≤ pA + 8192 * (nT * (Lg.nctaid.x * Lg.nctaid.z)) := by exact_mod_cast h2
      have h1n : pA ≤ x := by exact_mod_cast h1
      omega))
      (Nat.mod_lt _ (by have := nT_ge; omega))
  · have hx : x = pB + 2 * ((64 * nT) * ((x - pB) / 2 / (64 * nT)) + (x - pB) / 2 % (64 * nT)) := by
      have := Nat.div_add_mod ((x - pB) / 2) (64 * nT); omega
    rw [hx]
    exact hB _ _ (Nat.div_lt_of_lt_mul (by
      rw [show 64 * nT * (64 * (Lg.nctaid.y * Lg.nctaid.z)) = 4096 * (nT * (Lg.nctaid.y * Lg.nctaid.z)) by ring]
      have h2n : x + 2 ≤ pB + 8192 * (nT * (Lg.nctaid.y * Lg.nctaid.z)) := by exact_mod_cast h2
      have h1n : pB ≤ x := by exact_mod_cast h1
      omega))
      (Nat.mod_lt _ (by have := nT_ge; omega))

omit hF in
theorem split_eq {N A B R C : Nat} (hB : B < N) (hC : C < N) (h : N * A + B = N * R + C) : A = R ∧ B = C := by
  have hN : 0 < N := by omega
  have h1 := congrArg (· / N) h
  have h2 := congrArg (· % N) h
  simp only [Nat.mul_add_div hN, Nat.div_eq_of_lt hB, Nat.div_eq_of_lt hC, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hC, Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

omit hF in
/-- **The GEMM kernel computes `C_b = A_b·B_bᵀ` for every batched launch of full 64×64 tiles.** Take
any grid of `m × n × l` CTAs (`1 ≤ m, n, l ≤ 128`), `K = (64 * nT)`, `l` batches stored one after another:
A row-major `64m × (64 * nT)` per batch at `pA`, B row-major `64n × (64 * nT)` per batch at `pB`, C row-major
`64m × 64n` per batch at `pC`, the bases 16-byte aligned (`LaunchG`). Once every thread of every CTA
has finished, batch `b`'s C cell at row `R`, columns `Cc` and `Cc + 1` (even `Cc`) holds the pair of
bf16 values: row `R` of batch `b` of A against rows `Cc` and `Cc + 1` of batch `b` of B, summed over
the (64 * nT) columns in the exact arithmetic of TensorLean's semantics (`CvalG` on the stacked rows). Hypotheses on
global memory at launch: 16-bit loads fit 16 bits, A and B hold finite bf16 values, cells are
disjoint and at most 8 bytes, A and B lie outside C, and no cell straddles C's bounds. -/
theorem gemm_correct_all (hF : LaunchG Lg pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hA : ∀ R k, R < 64 * (Lg.nctaid.x * Lg.nctaid.z) → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pA + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hB : ∀ R k, R < 64 * (Lg.nctaid.y * Lg.nctaid.z) → k < (64 * nT) → ∃ v : 𝕜, M₀.load (pB + 2 * ((64 * nT) * R + k)) .w16 = some (.num .bf16 (v : ExtReal 𝕜)))
    (hdisj : MemRead.CellsDisjoint M₀) (hle8 : M₀.CellsLe8)
    (hregA : (pA : ℤ) + (8192 * nT) * Lg.nctaid.x * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pA)
    (hregB : (pB : ℤ) + (8192 * nT) * Lg.nctaid.y * Lg.nctaid.z ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ pB)
    (hcut : ∀ y cl, M₀.rd y = some cl → (y : ℤ) + cl.w.bytes ≤ pC ∨ Cend (Lg := Lg) (pC := pC) ≤ y ∨
      ((pC : ℤ) ≤ y ∧ (y : ℤ) + cl.w.bytes ≤ Cend (Lg := Lg) (pC := pC)))
    (regs : Fin Lg.nctaid.size → Fin 128 → RegFile 𝕜)
    {g_f : SGridConfig 𝕜 Lg.nctaid.size 128}
    (hrun : Relation.ReflTransGen (SGridStep Lg) (SGridConfig.init Sol.Tc.Gemm.body Lg regs M₀) g_f)
    (hfin : g_f.Finished) :
    ∀ b R Cc : Nat, b < Lg.nctaid.z → R < 64 * Lg.nctaid.x → Cc < 64 * Lg.nctaid.y → Cc % 2 = 0 →
      g_f.global.rd (pC + 2 * (64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * b) + R) + Cc)) =
        some ⟨.w32, .pair (.num .bf16 ((CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + Cc) : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((CvalG M₀ pA pB (64 * (Lg.nctaid.x * b) + R) (64 * (Lg.nctaid.y * b) + (Cc + 1)) : 𝕜) : ExtReal 𝕜))⟩ := by
  intro b R Cc hb hR hCc he
  have hnx : 0 < Lg.nctaid.x := by omega
  have hny : 0 < Lg.nctaid.y := by omega
  let cid : Dim3 := ⟨R / 64, Cc / 64, b⟩
  have hcx : cid.x < Lg.nctaid.x := by simp only [cid]; omega
  have hcy : cid.y < Lg.nctaid.y := by simp only [cid]; omega
  have hcz : cid.z < Lg.nctaid.z := hb
  let c0 : Fin Lg.nctaid.size := ⟨dim3Flat Lg.nctaid cid, dim3Flat_lt hcx hcy hcz⟩
  have hpos : Lg.nctaid.pos c0.val = cid := dim3_pos_flat hcx hcy hcz
  obtain ⟨i, sw, hsw, hrun0⟩ := cover hF c0 (R % 64) (Cc % 64) (by omega) (by omega) (by omega)
  have haddr : cAddr Lg pC c0 (R % 64) (Cc % 64) = pC + 2 * (64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * b) + R) + Cc) := by
    simp only [cAddr, hpos, cid]
    rw [show 64 * (R / 64) + R % 64 = R by omega, show 64 * (Cc / 64) + Cc % 64 = Cc by omega]
  rw [haddr] at hrun0
  obtain ⟨-, hw, -⟩ := gemm_grid hF hM16 (hMb_of hF hA hB) hdisj hle8 hregA hregB hcut regs hrun hfin
  obtain ⟨c', i', sw', v, hsw', hwd, hrun', hrd, hag⟩ := hw c0 i sw _ hsw hrun0
  obtain ⟨hw32, -, -, -⟩ := runs_at hF hsw hrun0
  obtain ⟨r', cc', hr', hcc', he', ha', hval⟩ := out_val hF c' i' hsw' hrun'
  obtain ⟨hx', hy', hz'⟩ := dim3_pos_lt c'.isLt
  simp only [cAddr] at ha'
  obtain ⟨h1, h2⟩ := split_eq (N := 64 * Lg.nctaid.y) (by omega) (by omega)
    (show 64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * (Lg.nctaid.pos c'.val).z) + (64 * (Lg.nctaid.pos c'.val).x + r')) +
      (64 * (Lg.nctaid.pos c'.val).y + cc') = 64 * Lg.nctaid.y * (64 * (Lg.nctaid.x * b) + R) + Cc by omega)
  rw [show 64 * (Lg.nctaid.x * (Lg.nctaid.pos c'.val).z) + (64 * (Lg.nctaid.pos c'.val).x + r') =
      64 * Lg.nctaid.x * (Lg.nctaid.pos c'.val).z + (64 * (Lg.nctaid.pos c'.val).x + r') by ring,
    show 64 * (Lg.nctaid.x * b) + R = 64 * Lg.nctaid.x * b + R by ring] at h1
  obtain ⟨h3, h4⟩ := split_eq (N := 64 * Lg.nctaid.x) (by omega) (by omega) h1
  rw [CvalT_eq hF, CvalT_eq hF, h3, h4, show 64 * (Lg.nctaid.pos c'.val).y + (cc' + 1) = Cc + 1 by omega, h2] at hval
  rw [hw32] at hrd hag
  rw [hrd, (hag _ hval).eq_of_pair]

end

end Sol.Tc.GemmOutG
