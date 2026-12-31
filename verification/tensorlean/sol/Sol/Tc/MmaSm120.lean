import Reconstruct.Numerics.TensorCore

/-!
# The tensor core's accumulation on sm_120, as measured

A card run (RTX 5060 Ti, `sm_120a`; `verification/gpu-checks/mma_model` in sol-torch-kernels)
compared `mma.sync.m16n8k16.row.col.f32.bf16.bf16.f32` bit for bit with MMA-Sim's fused dot-add
(`fusedDotAdd 25`) on 3,168 mmas. It matched every output except 167 whose terms all lie below
about `2^-132`; those, and all the rest, match one change: the alignment exponent is never below
`-133`, so no term is cut finer than `2^-158`. `fusedDotAddFloor` is that model, with the floor `e0`
as a parameter, and `abs_fusedDotAddFloor_sub_le` its error, the fork's `abs_fusedDotAddWith_sub_le`
with one more premise (`2^e0 ≤ pad`).
-/

namespace ErrorBound

open PtxSem.Semantics Spec.Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- `FDA(F)` with the alignment exponent at least `e0`: as `fusedDotAddWith`, but every term is cut
toward zero to a multiple of `2^(max emax e0 - F)`. -/
def fusedDotAddFloor (F p_out : ℕ) (fmt : FloatFormat) (e0 : ℤ) (c : 𝕜) (products : List (𝕜 × 𝕜)) : 𝕜 :=
  let terms : List (𝕜 × ℤ) := ((c, rawExp .fp32 c) :: products.map fun (a, b) =>
    (a * b, rawExp fmt a + rawExp fmt b)).filter (·.1 ≠ 0)
  let emax : ℤ := max (terms.foldl (fun e term => max e term.2) ((terms.head?.map (·.2)).getD 0)) e0
  let unit : 𝕜 := 2 ^ (emax - F)
  let sum := (terms.map fun term => truncate unit term.1).sum
  if (2 : 𝕜) ^ (128 : ℕ) ≤ |sum| then sum else roundTowardZero p_out FloatFormat.fp32.emin sum

/-- The `mma.sync` accumulation of bf16 elements into f32 as measured on sm_120: MMA-Sim's `FDA(25)`
with the alignment exponent at least `-133`. An assumption about the GPU beyond the PTX ISA, like
`Unspecified.TensorCoreModel`, checked bit for bit on an RTX 5060 Ti. -/
def Unspecified.Sm120Model (unspecified : Unspecified 𝕜) : Prop :=
  ∀ (c : 𝕜) (products : List (𝕜 × 𝕜)),
    unspecified.mma .bf16 c products = fusedDotAddFloor 25 FloatFormat.fp32.p .bf16 (-133) c products

/-- The error of `fusedDotAddFloor`: `abs_fusedDotAddWith_sub_le`'s bound, given `2^e0 ≤ pad`. -/
theorem abs_fusedDotAddFloor_sub_le (F p_out : ℕ) (fmt : FloatFormat) (e0 : ℤ) (c : 𝕜) (products : List (𝕜 × 𝕜)) (A B pad : 𝕜)
    (hA : ∀ p ∈ products, |p.1| ≤ A) (hB : ∀ p ∈ products, |p.2| ≤ B)
    (hpadC : (2 : 𝕜) ^ FloatFormat.fp32.emin ≤ pad)
    (hpadP : 2 ^ fmt.emin * (A + B) + 2 ^ fmt.emin * 2 ^ fmt.emin ≤ pad)
    (hpad0 : (2 : 𝕜) ^ e0 ≤ pad) :
    |fusedDotAddFloor F p_out fmt e0 c products - (c + (products.map fun p => p.1 * p.2).sum)| ≤
      ((products.length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (p_out : ℤ)))
          + 2 ^ (1 - (p_out : ℤ))) * (|c| + (products.map fun p => |p.1 * p.2|).sum)
        + (products.length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (p_out : ℤ))) * pad
        + 2 ^ (FloatFormat.fp32.emin - p_out + 1) := by
  set size := |c| + (products.map fun p => |p.1 * p.2|).sum with hsize
  set rel : 𝕜 := 2 ^ (1 - (p_out : ℤ)) with hrel
  set tiny : 𝕜 := 2 ^ (FloatFormat.fp32.emin - p_out + 1) with htiny
  set step : 𝕜 := 2 ^ (-(F : ℤ)) with hstep
  have hrel0 : 0 < rel := zpow_pos (by norm_num) _
  have htiny0 : 0 < tiny := zpow_pos (by norm_num) _
  have hstep0 : 0 < step := zpow_pos (by norm_num) _
  set all : List (𝕜 × ℤ) := (c, rawExp .fp32 c) :: products.map fun (a, b) =>
    (a * b, rawExp fmt a + rawExp fmt b) with hall
  have hsumAll : (all.map (·.1)).sum = c + (products.map fun p => p.1 * p.2).sum := by
    simp [hall, Function.comp_def]
  have hlenAll : all.length = products.length + 1 := by simp [hall]
  have hprodsNonneg : 0 ≤ (products.map fun p => |p.1 * p.2|).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _
  have hsize0 : 0 ≤ size := by positivity
  have hmag : ∀ t ∈ all, |t.1| ≤ size := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only; linarith
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      have : |p.1 * p.2| ≤ (products.map fun p => |p.1 * p.2|).sum :=
        List.single_le_sum (fun x hx => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
          exact abs_nonneg _) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only; linarith [abs_nonneg c]
  have hpow : ∀ t ∈ all, (2 : 𝕜) ^ t.2 ≤ |t.1| + pad := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have := two_zpow_rawExp_le FloatFormat.fp32 c
      simp only
      have : max |c| (2 ^ FloatFormat.fp32.emin) ≤ |c| + pad := by
        apply max_le <;> linarith [abs_nonneg c, (zpow_pos (by norm_num : (0 : 𝕜) < 2) FloatFormat.fp32.emin).le]
      linarith
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      have hm0 : (0 : 𝕜) < 2 ^ fmt.emin := zpow_pos (by norm_num) _
      have ha := two_zpow_rawExp_le fmt p.1
      have hb := two_zpow_rawExp_le fmt p.2
      have ha' : (2 : 𝕜) ^ rawExp fmt p.1 ≤ |p.1| + 2 ^ fmt.emin :=
        le_trans ha (max_le (by linarith) (by linarith [abs_nonneg p.1]))
      have hb' : (2 : 𝕜) ^ rawExp fmt p.2 ≤ |p.2| + 2 ^ fmt.emin :=
        le_trans hb (max_le (by linarith) (by linarith [abs_nonneg p.2]))
      have hpa := hA p hp
      have hpb := hB p hp
      simp only
      rw [zpow_add₀ (by norm_num : (2 : 𝕜) ≠ 0), abs_mul]
      have h0a : (0 : 𝕜) ≤ 2 ^ rawExp fmt p.1 := (zpow_pos (by norm_num) _).le
      have h0b : (0 : 𝕜) ≤ 2 ^ rawExp fmt p.2 := (zpow_pos (by norm_num) _).le
      have hprod : (2 : 𝕜) ^ rawExp fmt p.1 * 2 ^ rawExp fmt p.2 ≤
          (|p.1| + 2 ^ fmt.emin) * (|p.2| + 2 ^ fmt.emin) :=
        mul_le_mul ha' hb' h0b (by linarith [abs_nonneg p.1])
      nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  unfold fusedDotAddFloor
  simp only
  rw [← hall]
  set terms := all.filter (·.1 ≠ 0) with hterms
  have hsumTerms : (terms.map (·.1)).sum = c + (products.map fun p => p.1 * p.2).sum := by
    rw [hterms, sum_filter_ne_zero, hsumAll]
  set emax0 : ℤ := terms.foldl (fun e term => max e term.2) ((terms.head?.map (·.2)).getD 0) with hemax
  set emax : ℤ := max emax0 e0 with hemaxF
  set unit : 𝕜 := 2 ^ (emax - F) with hunit
  have hunit0 : 0 < unit := zpow_pos (by norm_num) _
  set sum := (terms.map fun term => truncate unit term.1).sum with hsum
  have hlenTerms : terms.length ≤ products.length + 1 := by
    rw [← hlenAll]; exact List.length_filter_le _ _
  have hcut : |sum - (c + (products.map fun p => p.1 * p.2).sum)| ≤ (products.length + 1) * unit := by
    rw [← hsumTerms]
    have := abs_sum_truncate_sub_le hunit0 terms
    have hlen : (terms.length : 𝕜) * unit ≤ (products.length + 1) * unit := by
      apply mul_le_mul_of_nonneg_right _ hunit0.le
      exact_mod_cast hlenTerms
    linarith
  have hexactLe : |c + (products.map fun p => p.1 * p.2).sum| ≤ size := by
    have := abs_sum_map_le products fun p => p.1 * p.2
    have := abs_add_le c (products.map fun p => p.1 * p.2).sum
    linarith
  have hrhs0 : 0 ≤ ((products.length + 1) * step * (1 + rel) + rel) * size
      + (products.length + 1) * step * (1 + rel) * pad + tiny := by
    have hpad0 : 0 ≤ pad := le_trans (zpow_pos (by norm_num) _).le hpadC
    positivity
  rcases hnil : terms with _ | ⟨t0, rest⟩
  · have hsum0 : sum = 0 := by simp [hsum, hnil]
    have hexact : c + (products.map fun p => p.1 * p.2).sum = 0 := by
      rw [← hsumTerms, hnil]; rfl
    rw [hsum0, hexact]
    simp only [abs_zero, roundTowardZero_zero, ite_self, sub_zero]
    linarith
  · have hmem : ∃ t ∈ terms, emax0 = t.2 := by
      rcases foldl_max_mem terms ((terms.head?.map (·.2)).getD 0) with h | h
      · refine ⟨t0, by rw [hnil]; exact List.mem_cons_self .., ?_⟩
        rw [hemax, h, hnil]; rfl
      · exact h
    obtain ⟨t, ht, hte⟩ := hmem
    have htAll : t ∈ all := (List.mem_filter.mp ht).1
    have hunitLe : unit ≤ step * (size + pad) := by
      rcases le_total emax0 e0 with hle | hle
      · have hunitEq : unit = 2 ^ e0 * step := by
          rw [hunit, hstep, hemaxF, max_eq_right hle, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : 𝕜) ≠ 0)]
        rw [hunitEq, mul_comm]
        apply mul_le_mul_of_nonneg_left _ hstep0.le
        linarith
      · have hunitEq : unit = 2 ^ t.2 * step := by
          rw [hunit, hstep, hemaxF, max_eq_left hle, hte, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : 𝕜) ≠ 0)]
        rw [hunitEq, mul_comm]
        apply mul_le_mul_of_nonneg_left _ hstep0.le
        linarith [hpow t htAll, hmag t htAll]
    have hcut' : |sum - (c + (products.map fun p => p.1 * p.2).sum)| ≤
        (products.length + 1) * step * (size + pad) := by
      have : (products.length + 1) * unit ≤ (products.length + 1) * (step * (size + pad)) :=
        mul_le_mul_of_nonneg_left hunitLe (by positivity)
      linarith
    have hpad0 : 0 ≤ pad := le_trans (zpow_pos (by norm_num) _).le hpadC
    have hD0 : 0 ≤ (products.length + 1) * step * (size + pad) := by positivity
    split_ifs with hbig
    · nlinarith [mul_nonneg hrel0.le hD0, mul_nonneg hrel0.le hsize0]
    · have hround := abs_roundTowardZero_sub_le p_out FloatFormat.fp32.emin sum
      rw [← hrel, ← htiny] at hround
      have htri := abs_add_le (roundTowardZero p_out FloatFormat.fp32.emin sum - sum)
        (sum - (c + (products.map fun p => p.1 * p.2).sum))
      rw [show roundTowardZero p_out FloatFormat.fp32.emin sum - sum +
        (sum - (c + (products.map fun p => p.1 * p.2).sum)) =
        roundTowardZero p_out FloatFormat.fp32.emin sum -
          (c + (products.map fun p => p.1 * p.2).sum) by ring] at htri
      have hsumLe : |sum| ≤ size + (products.length + 1) * step * (size + pad) := by
        have := abs_add_le (sum - (c + (products.map fun p => p.1 * p.2).sum))
          (c + (products.map fun p => p.1 * p.2).sum)
        rw [sub_add_cancel] at this
        linarith
      have hrelSum : rel * |sum| ≤ rel * (size + (products.length + 1) * step * (size + pad)) :=
        mul_le_mul_of_nonneg_left hsumLe hrel0.le
      nlinarith

end ErrorBound
