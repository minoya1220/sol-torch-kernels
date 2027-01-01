import Sol.Tc.GemmErrG
import Sol.Tc.GemmOutE

/-! # The GEMM within a float tolerance, on any `M × N` (`N` a multiple of 8)

As `GemmErrG`, on the edge launch: each output write that runs, taken as the hardware computes it
(`SymTerm.hwVal`: each `mma` by `MmaBf16`, each `add.f32` and the `cvt` to bf16 rounded to nearest),
holds a bf16 pair within `tolT` of the exact elements of C (`gemm_tolE_all`). Elements past the matrix
are zero, so they add nothing to the sums or to the bound. -/

namespace Sol.Tc.GemmErrE
open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmEnvE Sol.Tc.GemmFragE Sol.Tc.GemmOutE
open Sol.Tc.GemmFragG (chunk RAf RBf boF keysOf op_info a_arith b_arith)
open Sol.Tc.GemmEnvG (realOf laneOf tcVar_p)
open Sol.Tc.GemmAddrG (lookup_mem)
open Sol.Tc.GemmOutG (addTree leaves leafRC cellOK srcTree valVars ldVar valVars_eq ldVar_eq srcTree_o wrT2_get foldl_add_sum rowT_get kIdx mmaSites perm16 sum_flatMap' leaves_prod pack_num)
open Sol.Tc.GemmErrG (addTreeH nodes height mma_leaf2 Etree tolT Etree_le sum_map_const' leaf_ch treesOK leafRowsOK)
open Sol.Tc.MmaErr (hw_add u32 e32 u32_nonneg e32_nonneg tree_hw rhoM padM tauM MmaBf16 mma_err mma_leaf hw_cvt u16 e16 u32_eq rhoM_le maxF32_ge maxF16_ge tauM_le e32_le)
open Sol.Tc.Poly (InB)
open Sol.Tc.GemmEpiTabG PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert

set_option linter.unusedSectionVars false
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT nH)
open Checks (nT_ge nT_le KK_eq nH_le leafRowsOK_ok range256 treesOK_ok)
open ChecksE
open Sol.Tc.GemmErrG (nT8 nT0 qH_le)

variable [GK] [Checks] [GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- An `mma` output element's 16 products, as pairs: row `RA + r` of the CTA's A tile against row
`RB + cc + 8 bo` of its B tile, over the 16 columns of its k-chunk, each element 0 past the matrix. -/
theorem prods_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (ha : InB Bd (aOf L c)) (i : Fin 128)
    {s n : Nat} {As Bs Cs : List SymTerm} (hl : mmaL.lookup (s, n) = some (As, Bs, Cs)) {j : Nat} (hj : j < 4) :
    (List.range 16).map (fun k => (fragA L M₀ c i s n (laneA (MmaShape.cAt (i.val % 32) j).1 k) (idxA (MmaShape.cAt (i.val % 32) j).1 k),
      fragB L M₀ c i s n (laneB k (MmaShape.cAt (i.val % 32) j).2) (idxB k (MmaShape.cAt (i.val % 32) j).2))) =
    (List.range 16).map fun k =>
      (Aval (aOf L c) M₀ (aBase (aOf L c)) (RAf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).1) (16 * chunk s n + k),
       Bval (aOf L c) M₀ (bBase (aOf L c)) (RBf s n (i.val / 32) + (MmaShape.cAt (i.val % 32) j).2 + 8 * boF s n) (16 * chunk s n + k)) := by
  have hcAt := MmaShape.cAt_spec (i.val % 32) (by omega) j hj
  have hr : (MmaShape.cAt (i.val % 32) j).1 < 16 := by rw [hcAt]; omega
  have hc8 : (MmaShape.cAt (i.val % 32) j).2 < 8 := by rw [hcAt]; omega
  apply List.map_congr_left
  intro k hk'
  have hk16 : k < 16 := List.mem_range.mp hk'
  rw [fragA_val L M₀ c ha i hl hr hk16, fragB_val L M₀ c ha i hl hc8 hk16]

/-! ## The hardware's valuation -/

section
variable (U : Unspecified 𝕜) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)

/-- An `mma` output element's products, as the tensor core takes them: A's and B's fragment
elements, pair by pair. -/
def mmaPr (i : Fin 128) (s n j : Nat) : List (𝕜 × 𝕜) :=
  (List.range 16).map fun k => (fragA L M₀ c i s n (laneA (MmaShape.cAt (i.val % 32) j).1 k) (idxA (MmaShape.cAt (i.val % 32) j).1 k),
    fragB L M₀ c i s n (laneB k (MmaShape.cAt (i.val % 32) j).2) (idxB k (MmaShape.cAt (i.val % 32) j).2))

/-- The main loop's valuation on the hardware: each `mma` product, the tensor core's accumulation
(`unspecified.mma`) of its products and the zero accumulator, fit to f32, as `SymTerm.hwVal` values
an `mma`; everything else as the semantics has it. -/
def envPH (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p 0 =>
    if p % 16 = 6 then (FP.fit .f32 {} ((U.mma .bf16 0 (mmaPr L M₀ c i s (p / 256) (p / 16 % 16)) : 𝕜) : ExtReal 𝕜)).map (.num .fp32)
    else E1 L M₀ c i v
  | _ => E1 L M₀ c i v

/-- The value thread `i` stores at epilogue site `s`, on the hardware. -/
def stwH (i : Fin 128) (s : Nat) : Option (Val 𝕜) :=
  (stwL.lookup s).bind fun x => x.2.hwVal U (envPH U L M₀ c i) M₀

/-- `stwH` by a thread number. -/
def stwHn (o s : Nat) : Option (Val 𝕜) := if h : o < 128 then stwH U L M₀ c ⟨o, h⟩ s else none

/-- The valuation of the output writes on the hardware: each epilogue load element, the hardware's
value of the stored half it reads; everything else the semantics'. -/
def envH (i : Fin 128) (v : Var) : Option (Val 𝕜) :=
  match v with
  | .warpValue s p m =>
    if p = 2 ∧ 2 ≤ m ∧ m < 6 ∧ 749 ≤ s ∧ s < 757 then
      (stwHn U L M₀ c (wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 / 16 % 128)
        (711 + wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 % 16)).bind
        (Val.partAt 1 ((ldA i.val s + 4 * (m - 2)) % 8 / 4))
    else envV L M₀ c i v
  | _ => envV L M₀ c i v

/-- The magnitudes of one k-chunk's products: row `r` of the CTA's A tile against row `cc` of its B
tile. -/
def Sch (r cc ch : Nat) : 𝕜 :=
  ((List.range 16).map fun k => |Aval (aOf L c) M₀ (aBase (aOf L c)) r (16 * ch + k) * Bval (aOf L c) M₀ (bBase (aOf L c)) cc (16 * ch + k)|).sum

/-- The magnitudes of all (64 * nT) products of row `r` of A's tile against row `cc` of B's. -/
def Stile (r cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => |Aval (aOf L c) M₀ (aBase (aOf L c)) r k * Bval (aOf L c) M₀ (bBase (aOf L c)) cc k|).sum

end

/-! ## Checks on the epilogue's terms -/

/-! ## One `mma` output element -/

/-- A product leaf of writer `o`'s tree on the hardware: its `mma` element, within `rhoM` of its
k-chunk's magnitudes and `tauM` of the exact product. -/
theorem leaf_hw (U : Unspecified 𝕜) (htc : MmaBf16 U) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax)
    (o : Fin 128) {v : Var} {r cc ch : Nat} (h : leafRC o.val v = some (r, cc, ch)) (hr : r < 64) (hcc : cc < 64) :
    ∃ x : 𝕜, envPH U L M₀ c o v = some (.num .fp32 (x : ExtReal 𝕜)) ∧
      |x - prodF L M₀ c o v| ≤ rhoM * Sch L M₀ c r cc ch + tauM amax := by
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
      have hch : chunk s (p / 256) < (4 * nT) := by simp only [chunk]; split_ifs <;> omega
      have hPr := prods_eq L M₀ c ha o (mmaL_eq ▸ hl) hj
      rw [MmaShape.cAt_spec _ (by omega) _ hj] at hPr
      have hPr' : mmaPr L M₀ c o s (p / 256) (p / 16 % 16) = (List.range 16).map fun k =>
          (Aval (aOf L c) M₀ (aBase (aOf L c)) (RAf s (p / 256) (o.val / 32) + (o.val % 32 / 4 + 8 * (p / 16 % 16 / 2))) (16 * chunk s (p / 256) + k),
           Bval (aOf L c) M₀ (bBase (aOf L c)) (RBf s (p / 256) (o.val / 32) + (2 * (o.val % 32 % 4) + p / 16 % 16 % 2) + 8 * boF s (p / 256))
             (16 * chunk s (p / 256) + k)) := by
        simp only [mmaPr, MmaShape.cAt_spec _ (by omega) _ hj]; exact hPr
      set Pr := mmaPr L M₀ c o s (p / 256) (p / 16 % 16) with hPrdef
      have hlen : Pr.length = 16 := by rw [hPr']; simp
      have hA : ∀ q ∈ Pr, |q.1| ≤ amax := by
        intro q hq; rw [hPr'] at hq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
        exact hAel _ _ hr (by have := List.mem_range.mp hk; omega)
      have hB : ∀ q ∈ Pr, |q.2| ≤ amax := by
        intro q hq; rw [hPr'] at hq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
        exact hBel _ _ hcc (by have := List.mem_range.mp hk; omega)
      have hSv : (Pr.map fun q => |q.1 * q.2|).sum = Sch L M₀ c
          (RAf s (p / 256) (o.val / 32) + (o.val % 32 / 4 + 8 * (p / 16 % 16 / 2)))
          (RBf s (p / 256) (o.val / 32) + (2 * (o.val % 32 % 4) + p / 16 % 16 % 2) + 8 * boF s (p / 256))
          (chunk s (p / 256)) := by
        rw [hPr']; simp only [Sch, List.map_map, Function.comp_def]
      have hS : (Pr.map fun q => |q.1 * q.2|).sum ≤ 2 ^ (100 : ℕ) := by
        have hle : ∀ x ∈ Pr.map (fun q => |q.1 * q.2|), x ≤ amax * amax := by
          intro x hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          rw [abs_mul]
          exact mul_le_mul (hA q hq) (hB q hq) (abs_nonneg _) ham0
        have := List.sum_le_length_nsmul _ _ hle
        simp only [List.length_map, hlen, nsmul_eq_mul] at this
        have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
        have h3 : (16 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (100 : ℕ) := by norm_num
        push_cast at this
        nlinarith
      obtain ⟨x, hx, hxe⟩ := mma_leaf2 U htc Pr hlen amax ham0 ham hA hB hS
      refine ⟨x, ?_, ?_⟩
      · simp only [envPH, h6, ↓reduceIte, ← hPrdef, hx, Option.map_some]
      · have hpf : prodF L M₀ c o (.warpValue s p 0) = (Pr.map fun q => q.1 * q.2).sum := by
          simp only [prodF, Sol.Tc.mmaAcc]
          rw [fragC_eq L M₀ c o (mmaL_eq ▸ hl) hj, foldl_add_sum (f := fun k =>
            fragA L M₀ c o s (p / 256) (laneA (MmaShape.cAt (o.val % 32) (p / 16 % 16)).1 k)
              (idxA (MmaShape.cAt (o.val % 32) (p / 16 % 16)).1 k) *
            fragB L M₀ c o s (p / 256) (laneB k (MmaShape.cAt (o.val % 32) (p / 16 % 16)).2)
              (idxB k (MmaShape.cAt (o.val % 32) (p / 16 % 16)).2)), zero_add]
          simp only [hPrdef, mmaPr, List.map_map, Function.comp_def]
        rw [hpf, ← hSv]
        exact hxe
  | _ => simp [leafRC] at h

/-! ## One output column's add tree -/

theorem Stile_eq (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r cc : Nat) :
    Stile L M₀ c r cc = ((List.range (4 * nT)).map (Sch L M₀ c r cc)).sum := by
  rw [Stile, range256, List.map_flatMap, sum_flatMap']
  congr 1

theorem Stile_le (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (amax : 𝕜) (ham0 : 0 ≤ amax)
    (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax)
    {r cc : Nat} (hr : r < 64) (hcc : cc < 64) :
    0 ≤ Stile L M₀ c r cc ∧ Stile L M₀ c r cc ≤ 2 ^ (89 : ℕ) := by
  constructor
  · exact List.sum_nonneg (fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hle : ∀ x ∈ (List.range (64 * nT)).map (fun k => |Aval (aOf L c) M₀ (aBase (aOf L c)) r k * Bval (aOf L c) M₀ (bBase (aOf L c)) cc k|),
      x ≤ amax * amax := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [abs_mul]
    exact mul_le_mul (hAel r k hr (List.mem_range.mp hk)) (hBel cc k hcc (List.mem_range.mp hk)) (abs_nonneg _) ham0
  have := List.sum_le_length_nsmul _ _ hle
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at this
  have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
  have h3 : ((64 * nT) : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (89 : ℕ) := by have := nT8 (𝕜 := 𝕜); norm_num; linarith
  push_cast at this
  simp only [Stile]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- One output column's add tree on the hardware: within `Etree` of the column's exact sum. -/
theorem cell_hw (U : Unspecified 𝕜) (htc : MmaBf16 U) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax)
    {t s m r cc : Nat} (hcell : cellOK t s m r cc = true) (hr : r < 64) (hcc : cc < 64)
    {o : Nat} {T : SymTerm} (hsrc : srcTree t s m = some (o, T)) (ho : o < 128)
    (hT : addTreeH T = true ∧ nodes T = (4 * nT) ∧ height T ≤ nH) :
    ∃ h : 𝕜, T.hwVal U (envPH U L M₀ c ⟨o, ho⟩) M₀ = some (.num .fp32 (h : ExtReal 𝕜)) ∧
      |h - CvalT L M₀ c r cc| ≤ Etree amax (Stile L M₀ c r cc) := by
  have hsum := cell_sum L M₀ c ha hcell hsrc ho
  have hc' := hcell
  simp only [cellOK, hsrc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc'
  obtain ⟨⟨⟨-, hlen⟩, hall⟩, hcnt⟩ := hc'
  let chf : Var → Nat := fun v => ((leafRC o v).map (·.2.2)).getD 99
  let fH : Var → 𝕜 := fun v => realOf ((envPH U L M₀ c ⟨o, ho⟩ v).bind (FP.ofVal .fp32))
  obtain ⟨τ, hτ⟩ : ∃ τ : 𝕜, τ = tauM amax := ⟨_, rfl⟩
  let δ : Var → 𝕜 := fun v => rhoM * Sch L M₀ c r cc (chf v) + τ
  have hrc : ∀ v ∈ leaves T, ∃ ch, leafRC o v = some (r, cc, ch) := by
    intro v hv
    have := hall v hv
    rcases hrc : leafRC o v with _ | ⟨ra, rb, c'⟩
    · rw [hrc] at this; cases this
    rw [hrc] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨c', rfl⟩
  have hleaf : ∀ v ∈ leaves T, envPH U L M₀ c ⟨o, ho⟩ v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧
      |fH v - prodF L M₀ c ⟨o, ho⟩ v| ≤ δ v := by
    intro v hv
    obtain ⟨ch, hch⟩ := hrc v hv
    obtain ⟨x, hx, hxe⟩ := leaf_hw U htc L M₀ c ha amax ham0 ham hAel hBel ⟨o, ho⟩ hch hr hcc
    have hfx : fH v = x := by simp [fH, hx, realOf, FP.ofVal]
    refine ⟨by rw [hfx]; exact hx, ?_⟩
    rw [hfx]
    simpa [δ, chf, hch, hτ] using hxe
  have habs : ∀ v ∈ leaves T, |prodF L M₀ c ⟨o, ho⟩ v| ≤ Sch L M₀ c r cc (chf v) := by
    intro v hv
    obtain ⟨ch, hch⟩ := hrc v hv
    rw [leaf_prod L M₀ c ha ⟨o, ho⟩ hch]
    simp only [chf, hch, Option.map_some, Option.getD_some, Sch]
    exact abs_sum_map_le _ _
  have hperm : ((leaves T).map chf).Perm (List.range (4 * nT)) :=
    perm16 (by simpa using hlen) (fun c' hc' => by simpa [chf] using hcnt c' (List.mem_range.mpr hc'))
  have hSsum : ((leaves T).map fun v => Sch L M₀ c r cc (chf v)).sum = Stile L M₀ c r cc := by
    rw [Stile_eq, show (fun v => Sch L M₀ c r cc (chf v)) = Sch L M₀ c r cc ∘ chf from rfl, ← List.map_map,
      (hperm.map _).sum_eq]
  have hδsum : ((leaves T).map δ).sum = rhoM * Stile L M₀ c r cc + (4 * nT) * τ := by
    simp only [δ, List.sum_map_add, sum_map_const']
    rw [← hSsum, List.sum_map_mul_left, (by simpa using hlen : (leaves T).length = (4 * nT))]
    norm_num
  have hMle : ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum ≤ Stile L M₀ c r cc := by
    rw [← hSsum]; exact List.sum_le_sum habs
  have hM0 : 0 ≤ ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  obtain ⟨hS0, hS1⟩ := Stile_le L M₀ c amax ham0 ham hAel hBel hr hcc
  have hq1 : (1 : 𝕜) ≤ (1 + u32) ^ nH := one_le_pow₀ (by linarith [u32_nonneg (𝕜 := 𝕜)])
  have hq2 := qH_le (𝕜 := 𝕜)
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 : τ ≤ 1 := hτ ▸ tauM_le ham0 ham
  have ht0 : (0 : 𝕜) ≤ τ := by
    rw [hτ]; simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hov : (1 + u32) ^ nH * (((leaves T).map δ).sum + ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum)
      + nodes T * (1 + u32) ^ nH * e32 ≤ FloatFormat.fp32.maxFinite := by
    rw [hδsum, hT.2.1]
    generalize Stile L M₀ c r cc = S at *
    generalize ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum = Mx at *
    generalize (1 + u32 : 𝕜) ^ nH = q at *
    generalize (rhoM : 𝕜) = ρ at *
    generalize (e32 : 𝕜) = e at *
    generalize (FloatFormat.fp32.maxFinite : 𝕜) = mf at *
    have hrS : ρ * S ≤ S := by nlinarith
    have h0 : 0 ≤ ρ * S + (4 * nT) * τ + Mx := by positivity
    have hX : q * (ρ * S + (4 * nT) * τ + Mx) ≤ 2 * (ρ * S + (4 * nT) * τ + Mx) := mul_le_mul_of_nonneg_right hq2 h0
    have hY : q * e ≤ 2 * 1 := mul_le_mul hq2 he1 he0 (by norm_num)
    have h4 : 2 * (2 * (2 : 𝕜) ^ (89 : ℕ) + (4 * nT)) + (8 * nT) ≤ 2 ^ (127 : ℕ) := by
      have := nT8 (𝕜 := 𝕜); norm_num; linarith
    have hn := nT0 (𝕜 := 𝕜)
    have hτn : (4 * nT : 𝕜) * τ ≤ (4 * nT) * 1 := mul_le_mul_of_nonneg_left ht1 (by linarith)
    have hZ : (4 * nT : 𝕜) * (q * e) ≤ (4 * nT) * (2 * 1) := mul_le_mul_of_nonneg_left hY (by linarith)
    push_cast
    nlinarith
  obtain ⟨w, h, hw, hof, herr, hnum⟩ := tree_hw U nH T hT.1 hT.2.2 hleaf hov
  refine ⟨h, by rw [hw, hnum (by rw [hT.2.1]; have := nT_ge; omega)], ?_⟩
  rw [hsum, hδsum, hT.2.1, hτ] at herr
  have hq0 : (0 : 𝕜) ≤ (1 + u32) ^ nH - 1 := by linarith
  have hMq := mul_le_mul_of_nonneg_left hMle hq0
  simp only [Etree]
  push_cast at herr
  generalize Stile L M₀ c r cc = S at *
  generalize ((leaves T).map fun v => |prodF L M₀ c ⟨o, ho⟩ v|).sum = Mx at *
  generalize (1 + u32 : 𝕜) ^ nH = q at *
  linarith

/-! ## Every stored tree on the hardware -/

theorem Sch_le (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (amax : 𝕜) (ham0 : 0 ≤ amax)
    (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax)
    {r cc ch : Nat} (hr : r < 64) (hcc : cc < 64) (hch : ch < (4 * nT)) :
    0 ≤ Sch L M₀ c r cc ch ∧ Sch L M₀ c r cc ch ≤ 2 ^ (84 : ℕ) := by
  constructor
  · exact List.sum_nonneg (fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hle : ∀ x ∈ (List.range 16).map (fun k => |Aval (aOf L c) M₀ (aBase (aOf L c)) r (16 * ch + k) *
      Bval (aOf L c) M₀ (bBase (aOf L c)) cc (16 * ch + k)|), x ≤ amax * amax := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hk
    rw [abs_mul]
    exact mul_le_mul (hAel r _ hr (by omega)) (hBel cc _ hcc (by omega)) (abs_nonneg _) ham0
  have := List.sum_le_length_nsmul _ _ hle
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at this
  have h2 : amax * amax ≤ 2 ^ (40 : ℕ) * 2 ^ (40 : ℕ) := mul_le_mul ham ham ham0 (by positivity)
  have h3 : (16 : 𝕜) * (2 ^ (40 : ℕ) * 2 ^ (40 : ℕ)) ≤ 2 ^ (84 : ℕ) := by norm_num
  push_cast at this
  simp only [Sch]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- A stored tree on the hardware has an f32 value. -/
theorem tree_ex (U : Unspecified 𝕜) (htc : MmaBf16 U) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax)
    (o : Fin 128) {T : SymTerm} (hT : addTreeH T = true ∧ nodes T = (4 * nT) ∧ height T ≤ nH)
    (hlen : (leaves T).length = (4 * nT))
    (hlv : ∀ v ∈ leaves T, ∃ ra rb ch, leafRC o.val v = some (ra, rb, ch) ∧ ra < 64 ∧ rb < 64) :
    ∃ h : 𝕜, T.hwVal U (envPH U L M₀ c o) M₀ = some (.num .fp32 (h : ExtReal 𝕜)) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : 𝕜, τ = tauM amax := ⟨_, rfl⟩
  let SchV : Var → 𝕜 := fun v => match leafRC o.val v with
    | some (ra, rb, ch) => Sch L M₀ c ra rb ch
    | none => 0
  let fH : Var → 𝕜 := fun v => realOf ((envPH U L M₀ c o v).bind (FP.ofVal .fp32))
  let δ : Var → 𝕜 := fun v => rhoM * SchV v + τ
  have hleaf : ∀ v ∈ leaves T, envPH U L M₀ c o v = some (.num .fp32 ((fH v : 𝕜) : ExtReal 𝕜)) ∧
      |fH v - prodF L M₀ c o v| ≤ δ v := by
    intro v hv
    obtain ⟨ra, rb, ch, hch, hra, hrb⟩ := hlv v hv
    obtain ⟨x, hx, hxe⟩ := leaf_hw U htc L M₀ c ha amax ham0 ham hAel hBel o hch hra hrb
    have hfx : fH v = x := by simp [fH, hx, realOf, FP.ofVal]
    refine ⟨by rw [hfx]; exact hx, ?_⟩
    rw [hfx]
    simpa [δ, SchV, hch, hτ] using hxe
  have hS : ∀ v ∈ leaves T, 0 ≤ SchV v ∧ SchV v ≤ 2 ^ (84 : ℕ) := by
    intro v hv
    obtain ⟨ra, rb, ch, hch, hra, hrb⟩ := hlv v hv
    simpa [SchV, hch] using Sch_le L M₀ c amax ham0 ham hAel hBel hra hrb (leaf_ch hch)
  have habs : ∀ v ∈ leaves T, |prodF L M₀ c o v| ≤ 2 ^ (84 : ℕ) := by
    intro v hv
    obtain ⟨ra, rb, ch, hch, hra, hrb⟩ := hlv v hv
    rw [leaf_prod L M₀ c ha o hch]
    exact (abs_sum_map_le _ _).trans (Sch_le L M₀ c amax ham0 ham hAel hBel hra hrb (leaf_ch hch)).2
  have hr1 := rhoM_le (𝕜 := 𝕜)
  have hr0 : (0 : 𝕜) ≤ rhoM := by simp only [rhoM]; positivity
  have ht1 : τ ≤ 1 := hτ ▸ tauM_le ham0 ham
  have hδle : ∀ x ∈ (leaves T).map δ, x ≤ 2 ^ (84 : ℕ) + 1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0, h1⟩ := hS v hv
    have : rhoM * SchV v ≤ SchV v := by nlinarith
    simp only [δ]; linarith
  have hMle : ∀ x ∈ (leaves T).map (fun v => |prodF L M₀ c o v|), x ≤ 2 ^ (84 : ℕ) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact habs v hv
  have hΔ := List.sum_le_length_nsmul _ _ hδle
  have hM := List.sum_le_length_nsmul _ _ hMle
  simp only [List.length_map, hlen, nsmul_eq_mul] at hΔ hM
  have hΔ0 : 0 ≤ ((leaves T).map δ).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0, -⟩ := hS v hv
    have ht0 : (0 : 𝕜) ≤ τ := by
      rw [hτ]; simp only [tauM, padM, Dy.flushEta_toField]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
    simp only [δ]; positivity)
  have hM0 : 0 ≤ ((leaves T).map fun v => |prodF L M₀ c o v|).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _)
  have hq2 := qH_le (𝕜 := 𝕜)
  have he1 := e32_le (𝕜 := 𝕜)
  have he0 := e32_nonneg (𝕜 := 𝕜)
  have hm := maxF32_ge (𝕜 := 𝕜)
  have hov : (1 + u32) ^ nH * (((leaves T).map δ).sum + ((leaves T).map fun v => |prodF L M₀ c o v|).sum)
      + nodes T * (1 + u32) ^ nH * e32 ≤ FloatFormat.fp32.maxFinite := by
    rw [hT.2.1]
    generalize ((leaves T).map δ).sum = Δ at *
    generalize ((leaves T).map fun v => |prodF L M₀ c o v|).sum = Mx at *
    generalize (1 + u32 : 𝕜) ^ nH = q at *
    generalize (e32 : 𝕜) = e at *
    generalize (FloatFormat.fp32.maxFinite : 𝕜) = mf at *
    push_cast at hΔ hM ⊢
    have h0 : 0 ≤ Δ + Mx := by positivity
    have hX : q * (Δ + Mx) ≤ 2 * (Δ + Mx) := mul_le_mul_of_nonneg_right hq2 h0
    have hY : q * e ≤ 2 * 1 := mul_le_mul hq2 he1 he0 (by norm_num)
    have h4 : 2 * ((4 * nT) * ((2 : 𝕜) ^ (84 : ℕ) + 1) + (4 * nT) * 2 ^ (84 : ℕ)) + (8 * nT) ≤ 2 ^ (127 : ℕ) := by
      have := nT8 (𝕜 := 𝕜); norm_num; linarith
    have hn := nT0 (𝕜 := 𝕜)
    have hZ : (4 * nT : 𝕜) * (q * e) ≤ (4 * nT) * (2 * 1) := mul_le_mul_of_nonneg_left hY (by linarith)
    nlinarith
  obtain ⟨w, h, hw, -, -, hnum⟩ := tree_hw U nH T hT.1 hT.2.2 hleaf hov
  exact ⟨h, by rw [hw, hnum (by rw [hT.2.1]; have := nT_ge; omega)]⟩

/-! ## One output half -/

set_option maxHeartbeats 1000000 in
/-- One output half on the hardware: the bf16 of the column's add tree, within `tolT` of `C`. -/
theorem hw_half (U : Unspecified 𝕜) (htc : MmaBf16 U) (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size)
    (ha : InB Bd (aOf L c)) (amax : 𝕜) (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAel : ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax)
    (hBel : ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax)
    (i : Fin 128) {s m r cc : Nat} (h1 : 749 ≤ s) (h2 : s < 757) (h3 : 2 ≤ m) (h4 : m < 6)
    (hc : cellOK i.val s m r cc = true) (hr : r < 64) (hcc : cc < 64) :
    ∃ hb : 𝕜, (cvtT s m).hwVal U (envH U L M₀ c i) M₀ = some (.num .bf16 (hb : ExtReal 𝕜)) ∧
      |hb - CvalT L M₀ c r cc| ≤ tolT amax (Stile L M₀ c r cc) (CvalT L M₀ c r cc) := by
  rcases hsrc : srcTree i.val s m with _ | ⟨o, T⟩
  · simp [cellOK, hsrc] at hc
  have ho := srcTree_o hsrc
  have hx : 4 * (s - 749) + (m - 2) < 32 := by omega
  have hsrc' := hsrc
  unfold srcTree at hsrc'
  simp only [wrT2_get i.isLt hx] at hsrc'
  generalize he : wrT.getD (32 * i.val + (4 * (s - 749) + (m - 2))) 0 = e at hsrc'
  have he' : wrT.getD (32 * i.val + 4 * (s - 749) + (m - 2)) 0 = e := by rw [← he, Nat.add_assoc]
  split at hsrc'
  · rename_i A T0 T1 hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hsrc'
    obtain ⟨hoe, hT⟩ := hsrc'
    have hok := List.all_eq_true.mp treesOK_ok _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨ht0, ht1⟩, hn0⟩, hn1⟩, hh0⟩, hh1⟩ := hok
    have hrw := List.all_eq_true.mp (List.all_eq_true.mp leafRowsOK_ok o (List.mem_range.mpr ho)) _
      (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_append] at hrw
    obtain ⟨⟨hl0, hl1⟩, hlv⟩ := hrw
    have hlv' : ∀ v, v ∈ leaves T0 ∨ v ∈ leaves T1 → ∃ ra rb ch, leafRC o v = some (ra, rb, ch) ∧ ra < 64 ∧ rb < 64 := by
      intro v hv
      have := hlv v hv
      rcases hrc : leafRC o v with _ | ⟨ra, rb, ch⟩
      · rw [hrc] at this; cases this
      rw [hrc] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨ra, rb, ch, rfl, this.1, this.2⟩
    obtain ⟨x0, hx0⟩ := tree_ex U htc L M₀ c ha amax ham0 ham hAel hBel ⟨o, ho⟩ ⟨ht0, hn0, hh0⟩ hl0
      (fun v hv => hlv' v (.inl hv))
    obtain ⟨x1, hx1⟩ := tree_ex U htc L M₀ c ha amax ham0 ham hAel hBel ⟨o, ho⟩ ⟨ht1, hn1, hh1⟩ hl1
      (fun v hv => hlv' v (.inr hv))
    have hTs : addTreeH T = true ∧ nodes T = (4 * nT) ∧ height T ≤ nH := by
      rw [← hT]; split
      · exact ⟨ht0, hn0, hh0⟩
      · exact ⟨ht1, hn1, hh1⟩
    obtain ⟨xC, hxC, herr⟩ := cell_hw U htc L M₀ c ha amax ham0 ham hAel hBel hc hr hcc hsrc ho hTs
    have hpair : stwHn U L M₀ c o (711 + e % 16) = some (.pair (.num .fp32 (x0 : ExtReal 𝕜)) (.num .fp32 (x1 : ExtReal 𝕜))) := by
      have hlE : Sol.Tc.GemmRunE.stwL.lookup (711 + e % 16) = some (A, .app2 (.pack .b64) T0 T1) := by rw [stwL_eq]; exact hl
      simp only [stwHn, ho, ↓reduceDIte, stwH, hlE, Option.bind_some, SymTerm.hwVal, hx0, hx1, Option.bind_eq_bind]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval]
      exact pack_num _ _ _ _ _
    have henv : envH U L M₀ c i (.warpValue s 2 m) = some (.num .fp32 (xC : ExtReal 𝕜)) := by
      simp only [envH, show (2 = 2 ∧ 2 ≤ m ∧ m < 6 ∧ 749 ≤ s ∧ s < 757) by omega, ↓reduceIte, he', hoe, hpair,
        Option.bind_some]
      have hh : (ldA i.val s + 4 * (m - 2)) % 8 / 4 < 2 := by omega
      rcases Nat.lt_or_ge ((ldA i.val s + 4 * (m - 2)) % 8 / 4) 1 with hh0 | hh1
      · have h0 : (ldA i.val s + 4 * (m - 2)) % 8 / 4 = 0 := by omega
        rw [h0] at hT ⊢
        simp only [↓reduceIte] at hT
        subst hT
        rw [hx0] at hxC
        have : x0 = xC := by simpa using hxC
        simp [Val.partAt, this]
      · have h0 : (ldA i.val s + 4 * (m - 2)) % 8 / 4 = 1 := by omega
        rw [h0] at hT ⊢
        simp only [one_ne_zero, ↓reduceIte] at hT
        subst hT
        rw [hx1] at hxC
        have : x1 = xC := by simpa using hxC
        simp [Val.partAt, this]
    obtain ⟨hS0, hS1⟩ := Stile_le L M₀ c amax ham0 ham hAel hBel hr hcc
    obtain ⟨hE0, hE1⟩ := Etree_le (S := Stile L M₀ c r cc) ham0 ham hS0
    have hCle : |CvalT L M₀ c r cc| ≤ Stile L M₀ c r cc := by
      simp only [CvalT, Stile]
      refine (abs_sum_map_le _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have hxle : |xC| ≤ |CvalT L M₀ c r cc| + Etree amax (Stile L M₀ c r cc) := by
      have := abs_sub_abs_le_abs_sub xC (CvalT L M₀ c r cc); linarith
    have hm16 := maxF16_ge (𝕜 := 𝕜)
    have hmarg : |xC| ≤ FloatFormat.bf16.maxFinite := by
      have h4 : 4 * (2 : 𝕜) ^ (89 : ℕ) + 128 ≤ 2 ^ (127 : ℕ) := by norm_num
      have h5 : (FTy.bf16.fmt.maxFinite : 𝕜) = FloatFormat.bf16.maxFinite := rfl
      linarith
    obtain ⟨hb, hhb⟩ := hwFit_some_of_abs_le (𝕜 := 𝕜) .bf16 false (z := xC) hmarg
    have hhb' : hwFit .bf16 {} ((xC : 𝕜) : ExtReal 𝕜) = some (hb : ExtReal 𝕜) := hhb
    have hberr := abs_hwFit_sub_le (𝕜 := 𝕜) .bf16 {} hhb' hmarg
    refine ⟨hb, ?_, ?_⟩
    · simp only [cvtT, SymTerm.hwVal, henv, Option.bind_eq_bind, Option.bind_some]
      exact hw_cvt U M₀ (by simp [FP.ofVal]) hhb'
    · have hb1 : |hb - xC| ≤ u16 * |xC| + e16 := hberr
      have hu16 : (0 : 𝕜) ≤ u16 := by simp only [u16, roundUnit]; positivity
      have hux : u16 * |xC| ≤ u16 * (|CvalT L M₀ c r cc| + Etree amax (Stile L M₀ c r cc)) :=
        mul_le_mul_of_nonneg_left hxle hu16
      have htri : |hb - CvalT L M₀ c r cc| ≤ |hb - xC| + |xC - CvalT L M₀ c r cc| := abs_sub_le _ _ _
      simp only [tolT]
      linarith
  · cases hsrc'

/-! ## The whole launch -/

section
variable {L : Launch 𝕜} {M₀ : Mem 𝕜} {M N pA pB pC : Nat}
open Sol.Tc.GemmLaunchE Sol.Tc.GemmInstrE Sol.Tc.GemmGridE PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge

omit [Spec.Transcendental 𝕜] in
/-- The magnitudes of the (64 * nT) products of C's element at batch `b`, row `R`, column `Cc`. -/
def SE (M₀ : Mem 𝕜) (M N pA pB b R Cc : Nat) : 𝕜 :=
  ((List.range (64 * nT)).map fun k => |bfR M₀ (pA + 2 * ((64 * nT) * (M * b + R) + k)) *
    bfR M₀ (pB + 2 * ((64 * nT) * (N * b + Cc) + k))|).sum

variable (hF : LaunchE L M N pA pB pC)
include hF

theorem aval_at (c : Fin L.nctaid.size) (r k : Nat) :
    Aval (aOf L c) M₀ (aBase (aOf L c)) r k =
      if 64 * (L.nctaid.pos c.val).x + r < M then
        bfR M₀ (pA + 2 * ((64 * nT) * (M * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).x + r)) + k))
      else 0 := by
  have h4 := eval_a4 hF c
  have hm := eval_mP hF c
  obtain ⟨h70, -⟩ := eval_a7 hF c
  have hx0 : aOf L c 0 = (L.nctaid.pos c.val).x := rfl
  have hz7 : aOf L c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [Sol.Tc.Poly.eval_atom] at h4
  have hAB : (aBase (aOf L c) : ℤ) = pA + (8192 * nT) * (L.nctaid.pos c.val).x + (128 * nT) * M * (L.nctaid.pos c.val).z := by
    unfold aBase baseAP
    simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom, hm,
      hx0, hz7]
    have : (0 : ℤ) ≤ (128 * nT) * ((M : ℤ) * (L.nctaid.pos c.val).z) := by positivity
    rw [Int.toNat_of_nonneg (by rw [h4]; push_cast; positivity)]
    linarith
  have e1 : aBase (aOf L c) + 2 * ((64 * nT) * r + k) =
      pA + 2 * ((64 * nT) * (M * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).x + r)) + k) := by
    zify; rw [hAB]; ring
  simp only [Aval, hm, hx0, e1]
  by_cases h : 64 * (L.nctaid.pos c.val).x + r < M
  · rw [if_pos (by exact_mod_cast h), if_pos h]
  · rw [if_neg (by exact_mod_cast h), if_neg h]

theorem bval_at (c : Fin L.nctaid.size) (cc k : Nat) :
    Bval (aOf L c) M₀ (bBase (aOf L c)) cc k =
      if 64 * (L.nctaid.pos c.val).y + cc < N then
        bfR M₀ (pB + 2 * ((64 * nT) * (N * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).y + cc)) + k))
      else 0 := by
  have h5 := eval_a5 hF c
  have hn := eval_nP hF c
  obtain ⟨h70, -⟩ := eval_a7 hF c
  have hy0 : aOf L c 1 = (L.nctaid.pos c.val).y := rfl
  have hz7 : aOf L c 7 = (L.nctaid.pos c.val).z := rfl
  simp only [Sol.Tc.Poly.eval_atom] at h5
  have hBB : (bBase (aOf L c) : ℤ) = pB + (8192 * nT) * (L.nctaid.pos c.val).y + (128 * nT) * N * (L.nctaid.pos c.val).z := by
    unfold bBase baseBP
    simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_scale, Sol.Tc.Poly.eval_mul, Sol.Tc.Poly.eval_atom, hn,
      hy0, hz7]
    have : (0 : ℤ) ≤ (128 * nT) * ((N : ℤ) * (L.nctaid.pos c.val).z) := by positivity
    rw [Int.toNat_of_nonneg (by rw [h5]; push_cast; positivity)]
    linarith
  have e2 : bBase (aOf L c) + 2 * ((64 * nT) * cc + k) =
      pB + 2 * ((64 * nT) * (N * (L.nctaid.pos c.val).z + (64 * (L.nctaid.pos c.val).y + cc)) + k) := by
    zify; rw [hBB]; ring
  simp only [Bval, hn, hy0, e2]
  by_cases h : 64 * (L.nctaid.pos c.val).y + cc < N
  · rw [if_pos (by exact_mod_cast h), if_pos h]
  · rw [if_neg (by exact_mod_cast h), if_neg h]

theorem Stile_eqE (c : Fin L.nctaid.size) {r cc : Nat} (hR : 64 * (L.nctaid.pos c.val).x + r < M)
    (hC : 64 * (L.nctaid.pos c.val).y + cc < N) :
    Stile L M₀ c r cc = SE M₀ M N pA pB (L.nctaid.pos c.val).z (64 * (L.nctaid.pos c.val).x + r)
      (64 * (L.nctaid.pos c.val).y + cc) := by
  simp only [Stile, SE, aval_at hF c, bval_at hF c, if_pos hR, if_pos hC]

theorem tileA_le (c : Fin L.nctaid.size) {amax : 𝕜} (ham0 : 0 ≤ amax)
    (hAg : ∀ R k, R < M * L.nctaid.z → k < (64 * nT) → |bfR M₀ (pA + 2 * ((64 * nT) * R + k))| ≤ amax) :
    ∀ r k, r < 64 → k < (64 * nT) → |Aval (aOf L c) M₀ (aBase (aOf L c)) r k| ≤ amax := by
  intro r k _ hk
  rw [aval_at hF c]
  split_ifs with h
  · obtain ⟨-, -, hz⟩ := dim3_pos_lt c.isLt
    apply hAg _ k _ hk
    have : M * (L.nctaid.pos c.val).z + M ≤ M * L.nctaid.z := by
      calc M * (L.nctaid.pos c.val).z + M = M * ((L.nctaid.pos c.val).z + 1) := by ring
        _ ≤ M * L.nctaid.z := Nat.mul_le_mul_left _ hz
    omega
  · simpa using ham0

theorem tileB_le (c : Fin L.nctaid.size) {amax : 𝕜} (ham0 : 0 ≤ amax)
    (hBg : ∀ R k, R < N * L.nctaid.z → k < (64 * nT) → |bfR M₀ (pB + 2 * ((64 * nT) * R + k))| ≤ amax) :
    ∀ cc k, cc < 64 → k < (64 * nT) → |Bval (aOf L c) M₀ (bBase (aOf L c)) cc k| ≤ amax := by
  intro cc k _ hk
  rw [bval_at hF c]
  split_ifs with h
  · obtain ⟨-, -, hz⟩ := dim3_pos_lt c.isLt
    apply hBg _ k _ hk
    have : N * (L.nctaid.pos c.val).z + N ≤ N * L.nctaid.z := by
      calc N * (L.nctaid.pos c.val).z + N = N * ((L.nctaid.pos c.val).z + 1) := by ring
        _ ≤ N * L.nctaid.z := Nat.mul_le_mul_left _ hz
    omega
  · simpa using ham0

omit hF in
/-- **The GEMM within a float tolerance, on any `M × N` (`N` a multiple of 8), `K = (64 * nT)`.** For every
batched launch with partial edge tiles (`LaunchE`), every output write that runs, of every thread of
every CTA, taken as the hardware computes it, is at C's cell of batch `b`, row `R < M`, columns `Cc`,
`Cc + 1 < N`, and holds bf16 values `h0`, `h1` with `|h0 - CvalE b R Cc| ≤ tolT amax (SE b R Cc) (CvalE b R Cc)`,
where `SE b R Cc = Σ_k |A_b[R][k] · B_b[Cc][k]|` and `tolT ≈ 2^-8 |C| + 1.6·10^-6 · SE`. Each `mma`
follows `MmaBf16` (MMA-Sim's tensor-core accumulation or the sm_120 variant measured on an RTX 5060 Ti;
an assumption about the GPU beyond the PTX ISA), each `add.f32` and the `cvt` to bf16 round to
nearest. Hypotheses: every element of A and B at most `amax ≤ 2^40` in magnitude. -/
theorem gemm_tolE_all (hF : LaunchE L M N pA pB pC) (U : Unspecified 𝕜) (htc : MmaBf16 U) (amax : 𝕜)
    (ham0 : 0 ≤ amax) (ham : amax ≤ 2 ^ (40 : ℕ))
    (hAg : ∀ R k, R < M * L.nctaid.z → k < (64 * nT) → |bfR M₀ (pA + 2 * ((64 * nT) * R + k))| ≤ amax)
    (hBg : ∀ R k, R < N * L.nctaid.z → k < (64 * nT) → |bfR M₀ (pB + 2 * ((64 * nT) * R + k))| ≤ amax)
    (c : Fin L.nctaid.size) (i : Fin 128) {sw : SymGlobalWrite} (hsw : sw ∈ W_all (mvL L c) i)
    {a : Nat} (hr : sw.RunsAt (envV L M₀ c i) M₀ a) :
    ∃ r cc : Nat, r < 64 ∧ cc + 1 < 64 ∧ cc % 2 = 0 ∧
      64 * (L.nctaid.pos c.val).x + r < M ∧ 64 * (L.nctaid.pos c.val).y + cc + 1 < N ∧
      a = cAddrE L M N pC c r cc ∧
      let b := (L.nctaid.pos c.val).z
      let R := 64 * (L.nctaid.pos c.val).x + r
      let Cc := 64 * (L.nctaid.pos c.val).y + cc
      ∃ h0 h1 : 𝕜, sw.val.hwVal U (envH U L M₀ c i) M₀ = some (.pair (.num .bf16 (h0 : ExtReal 𝕜)) (.num .bf16 (h1 : ExtReal 𝕜))) ∧
        |h0 - CvalE M₀ M N pA pB b R Cc| ≤ tolT amax (SE M₀ M N pA pB b R Cc) (CvalE M₀ M N pA pB b R Cc) ∧
        |h1 - CvalE M₀ M N pA pB b R (Cc + 1)| ≤
          tolT amax (SE M₀ M N pA pB b R (Cc + 1)) (CvalE M₀ M N pA pB b R (Cc + 1)) := by
  have hA := inB_ok hF c
  have hAel := tileA_le hF c ham0 hAg
  have hBel := tileB_le hF c ham0 hBg
  obtain ⟨k, hk⟩ := hWc_ok (mvL L c) i sw hsw
  obtain ⟨b, hb, hbv, hwb⟩ := write_in (Sol.Tc.GemmRunE.mvOf_lt _ _) hk
  obtain ⟨r, cc, hr64, hcc, he, hadr, -, hgb, s1, m1, s2, m2, hvv, hc1, hc2, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    wOK_eval (M₀ := M₀) hF c i hb hwb
  have hgB : gB (aOf L c) i.val (gsE.getD b .unknown) = false := by
    rw [← bv_mvOf _ _ hb]; exact hbv
  obtain ⟨hR, hC⟩ := hgb.mp hgB
  have hcv := List.all_eq_true.mp (List.all_eq_true.mp cvtOK_ok b (List.mem_range.mpr hb)) sw hwb
  simp only [hvv, symTermEq_iff] at hcv
  obtain ⟨-, ha, -⟩ := hr
  rw [hadr] at ha
  simp only [Option.some.injEq, Val.int.injEq] at ha
  have hN8 := hF.N8
  have hC1 : 64 * (L.nctaid.pos c.val).y + cc + 1 < N := by omega
  refine ⟨r, cc, hr64, by omega, he, hR, hC1, by exact_mod_cast ha.symm, ?_⟩
  obtain ⟨x0, hx0, he0⟩ := hw_half U htc L M₀ c hA amax ham0 ham hAel hBel i b1 b2 b3 b4 hc1 hr64 hcc
  obtain ⟨x1, hx1, he1⟩ := hw_half U htc L M₀ c hA amax ham0 ham hAel hBel i b5 b6 b7 b8 hc2 hr64 (by omega)
  refine ⟨x0, x1, ?_, ?_, ?_⟩
  · rw [hcv]
    simp only [SymTerm.hwVal, hx0, hx1, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval]
    exact pack_num _ _ _ _ _
  · rw [← CvalT_eq hF c hR (by omega), ← Stile_eqE hF c hR (by omega)]; exact he0
  · rw [show 64 * (L.nctaid.pos c.val).y + cc + 1 = 64 * (L.nctaid.pos c.val).y + (cc + 1) by ring,
      ← CvalT_eq hF c hR (by omega), ← Stile_eqE hF c hR (by omega)]; exact he1

end

end Sol.Tc.GemmErrE
