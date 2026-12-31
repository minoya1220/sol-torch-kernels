import ErrBounds.Plan
import ErrBounds.Softmax
import Mathlib.Analysis.Complex.Exponential

/-!
# The exp model from a check of the GPU's exp

`realExp_expLike`: `Real.exp` has the properties the softmax proofs assume of `ex`.

`E_of_core` derives the softmax proofs' model of `E a b = fe (fsub a b)`, the computed
`exp(a - b)`, from two facts: the subtraction rounds with relative error `u`, and the GPU's exp
`fe` is within `εc exp(y) + ηc` of `exp(y)` for every float `y` in `[-(1 + u) R, 0]`. The second
is a finite check, one call per float32 in that range; `gpu/measure.py` runs it. For a row whose
elements lie within `R` of each other, and any cap `0 ≤ Rc`, the model holds with
`εE = (1 + εc) exp(u Rc) - 1` and `ηE = ηc + (2 + εc) exp(-(1 - u) Rc)`: below the cap the
subtraction's error moves the exponent by at most `u Rc`, above it both values are tiny.
-/

namespace ErrBounds

open Real

theorem realExp_expLike : ExpLike Real.exp where
  pos := Real.exp_pos
  zero := Real.exp_zero
  add := Real.exp_add
  mono := fun _ _ h => Real.exp_le_exp.2 h

theorem abs_exp_sub_one_le (t : ℝ) : |exp t - 1| ≤ exp |t| - 1 := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [add_one_le_exp t])]
  · rw [abs_of_neg h, abs_of_neg (by linarith [exp_lt_one_iff.2 h] : exp t - 1 < 0)]
    have h1 := add_one_le_exp t
    have h2 := add_one_le_exp (-t)
    -- 1 - e^t ≤ e^(-t) - 1, as e^t + e^(-t) ≥ 2
    have h3 : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos t, exp_pos (-t)]

/-- The computed `a - b` stays in the range that the check of `fe` covers. -/
theorem sub_range {u R a b d : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : |d - (a - b)| ≤ u * |a - b|) (hab : a ≤ b)
    (hR : b - a ≤ R) : d ≤ 0 ∧ -((1 + u) * R) ≤ d ∧ |d - (a - b)| ≤ u * R := by
  rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨by nlinarith, by nlinarith, h.trans (mul_le_mul_of_nonneg_left (by linarith) hu)⟩

/-- Rows whose range is at most `R`: `εE = (1 + εc) exp(u R) - 1`, `ηE = ηc`. -/
theorem E_of_core_small {u εc ηc R : ℝ} {fe : ℝ → ℝ} {fsub : ℝ → ℝ → ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hεc : 0 ≤ εc)
    (hsub : ∀ a b, |fsub a b - (a - b)| ≤ u * |a - b|)
    (hcore : ∀ y, -((1 + u) * R) ≤ y → y ≤ 0 → |fe y - exp y| ≤ εc * exp y + ηc)
    {a b : ℝ} (hab : a ≤ b) (hR : b - a ≤ R) :
    |fe (fsub a b) - exp (a - b)| ≤ ((1 + εc) * exp (u * R) - 1) * exp (a - b) + ηc := by
  obtain ⟨hd0, hdR, hdy⟩ := sub_range hu hu1 (hsub a b) hab hR
  set y := a - b
  set d := fsub a b
  have e1 : exp d = exp y * exp (d - y) := by rw [← exp_add]; ring_nf
  have e2 : |exp d - exp y| ≤ exp y * (exp (u * R) - 1) := by
    rw [e1, show exp y * exp (d - y) - exp y = exp y * (exp (d - y) - 1) by ring]
    exact abs_mul_le (abs_of_pos (exp_pos y)).le
      ((abs_exp_sub_one_le _).trans (by linarith [exp_le_exp.2 hdy]))
  have e4 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 (abs_le.1 e2).2) hεc
  tri [hcore d hdR hd0, e2]

/-- Any row, with a cap `Rc`: above it both values are below `exp(-(1 - u) Rc)`. -/
theorem E_of_core {u εc ηc R Rc : ℝ} {fe : ℝ → ℝ} {fsub : ℝ → ℝ → ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hεc : 0 ≤ εc) (hηc : 0 ≤ ηc) (hRc : 0 ≤ Rc)
    (hsub : ∀ a b, |fsub a b - (a - b)| ≤ u * |a - b|)
    (hcore : ∀ y, -((1 + u) * R) ≤ y → y ≤ 0 → |fe y - exp y| ≤ εc * exp y + ηc)
    {a b : ℝ} (hab : a ≤ b) (hR : b - a ≤ R) :
    |fe (fsub a b) - exp (a - b)| ≤
      ((1 + εc) * exp (u * Rc) - 1) * exp (a - b) + (ηc + (2 + εc) * exp (-(1 - u) * Rc)) := by
  have hey := exp_pos (a - b)
  have hX := exp_pos (-(1 - u) * Rc)
  rcases le_or_gt (b - a) Rc with h | h
  · -- the subtraction's error moves the exponent by at most u Rc
    have k := E_of_core_small hu hu1 hεc hsub (fun y h1 => hcore y (by nlinarith)) hab le_rfl
    have k1 : exp (u * (b - a)) ≤ exp (u * Rc) := exp_le_exp.2 (mul_le_mul_of_nonneg_left h hu)
    have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 + εc)) hey.le
    linarith [mul_nonneg (by linarith : 0 ≤ 2 + εc) hX.le]
  · -- both values are below exp(-(1 - u) Rc)
    obtain ⟨hd0, hdR, hdy⟩ := sub_range hu hu1 (hsub a b) hab hR
    obtain ⟨hs1, hs2⟩ := abs_le.1 ((hsub a b).trans_eq (by rw [abs_of_nonpos (by linarith : a - b ≤ 0)]))
    have k2 : exp (fsub a b) ≤ exp (-(1 - u) * Rc) := exp_le_exp.2 (by nlinarith)
    have k3 : exp (a - b) ≤ exp (-(1 - u) * Rc) := exp_le_exp.2 (by nlinarith)
    have k4 := mul_le_mul_of_nonneg_left k2 hεc
    have k5 : 0 ≤ ((1 + εc) * exp (u * Rc) - 1) * exp (a - b) :=
      mul_nonneg (by nlinarith [one_le_exp (by positivity : 0 ≤ u * Rc)]) hey.le
    have k6 : |exp (fsub a b) - exp (a - b)| ≤ 2 * exp (-(1 - u) * Rc) :=
      abs_le.2 ⟨by linarith [exp_pos (fsub a b)], by linarith⟩
    tri [hcore _ hdR hd0, k6]

end ErrBounds
