import PtxSem.Semantics.Float
import PtxSem.Semantics.FloatCodeIdioms

/-! # Checks of the float definitions the proofs rest on

The spec checks compare instruction terms by `rfl` and never unfold the float arithmetic, so a wrong
definition (say `add` computing a difference) would leave every spec check and every kernel calibration
unchanged. These theorems pin the definitions to IEEE results that are exact, so a changed definition
fails to build here. They hold for every ordered field, as the semantics does. `Sol/DefCalib.lean`
runs the same checks against deliberately wrong copies of the definitions, which must fail. -/

open PtxSem.Semantics Spec.Numerics

namespace Sol.DefCheck

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- A finite value as an extended real. -/
abbrev E (x : 𝕜) : ExtReal 𝕜 := ((x : 𝕜) : ExtReal 𝕜)

/-! ## fp32 codes decode to their IEEE values -/

/-- An fp32 code that is neither infinity decodes by its fields. -/
theorem ofBits32 (z : ℤ) (h1 : ¬ (z % 2 ^ 32 = (FP.negInf FloatFormat.fp32 : ℤ)))
    (h2 : ¬ (z % 2 ^ 32 = (FP.posInf FloatFormat.fp32 : ℤ))) :
    FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 z =
      (FloatCodeIdioms.decodeF32 (𝕜 := 𝕜) (z % 2 ^ 32).toNat).map E := by
  unfold FP.ofBits
  have hw : FloatBits.width FloatFormat.fp32 = 32 := rfl
  rw [if_neg (by rw [hw]; exact fun h => h1 h.2), if_neg (by rw [hw]; exact fun h => h2 h.2),
    FloatCodeIdioms.decode_fp32]
  congr 2

theorem bits_one : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x3F800000 = some (E (1)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_two : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x40000000 = some (E (2)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_three : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x40400000 = some (E (3)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_six : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x40C00000 = some (E (6)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_half : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x3F000000 = some (E (1 / 2)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_mone : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0xBF800000 = some (E (-1)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_zero : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x0 = some (E (0)) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_tiny : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x1 = some (E (2 ^ (-149 : ℤ))) := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

theorem bits_posinf : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x7F800000 = some ⊤ := by
  unfold FP.ofBits; rw [if_neg (by decide), if_pos (by decide)]

theorem bits_neginf : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0xFF800000 = some ⊥ := by
  unfold FP.ofBits; rw [if_pos (by decide)]

theorem bits_nan : FP.ofBits (𝕜 := 𝕜) FloatFormat.fp32 0x7FC00000 = none := by
  rw [ofBits32 _ (by decide) (by decide)]
  norm_num [FloatCodeIdioms.decodeF32, FloatCodeIdioms.expField, FloatCodeIdioms.mantField]

/-! ## Arithmetic gives the exact IEEE result where that result is exact -/

theorem add_ex : FP.add (E (1 : 𝕜)) (E 2) = some (E 3) := by
  show some (E (1 + 2)) = _; norm_num
theorem sub_ex : FP.sub (E (1 : 𝕜)) (E 3) = some (E (-2)) := by
  show some (E (1 - 3)) = _; norm_num
theorem mul_ex : FP.mul (E (2 : 𝕜)) (E 3) = some (E 6) := by
  show some (E (2 * 3)) = _; norm_num
theorem div_ex : FP.div (E (3 : 𝕜)) (E 2) = some (E (3 / 2)) := by
  simp [FP.div, E]
theorem fma_ex : FP.fma (E (2 : 𝕜)) (E 3) (E 1) = some (E 7) := by
  show some (E (2 * 3 + 1)) = _; norm_num
theorem bin_add : FP.bin .add (E (1 : 𝕜)) (E 2) = some (E 3) := add_ex
theorem bin_sub : FP.bin .sub (E (1 : 𝕜)) (E 3) = some (E (-2)) := sub_ex
theorem bin_mul : FP.bin .mul (E (2 : 𝕜)) (E 3) = some (E 6) := mul_ex
theorem bin_div : FP.bin .div (E (3 : 𝕜)) (E 2) = some (E (3 / 2)) := div_ex
theorem bin_min : FP.bin .min (E (1 : 𝕜)) (E 2) = some (E 1) := by
  simp [FP.bin, E]
theorem bin_max : FP.bin .max (E (1 : 𝕜)) (E 2) = some (E 2) := by
  simp [FP.bin, E]
theorem neg_ex : FP.neg (E (2 : 𝕜)) = E (-2) := rfl

/-! ## Infinities and the cases the semantics leaves without a value (IEEE: NaN, or an infinity whose
sign is a zero's); every value claim is empty there -/

theorem add_inf : FP.add (⊤ : ExtReal 𝕜) (E 1) = some ⊤ := rfl
theorem add_inf_ninf : FP.add (⊤ : ExtReal 𝕜) ⊥ = none := rfl
theorem mul_zero_inf : FP.mul (E (0 : 𝕜)) ⊤ = none := by simp [FP.mul, E]
theorem div_by_zero : FP.div (E (1 : 𝕜)) (E 0) = none := by simp [FP.div, E]
theorem neg_inf : FP.neg (⊤ : ExtReal 𝕜) = ⊥ := rfl

end Sol.DefCheck
