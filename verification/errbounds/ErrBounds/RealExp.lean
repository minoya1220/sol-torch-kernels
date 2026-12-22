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

/-- Rows whose range is at most `R`: `εE = (1 + εc) exp(u R) - 1`, `ηE = ηc`. -/
theorem E_of_core_small {u εc ηc R : ℝ} {fe : ℝ → ℝ} {fsub : ℝ → ℝ → ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hεc : 0 ≤ εc)
    (hsub : ∀ a b, |fsub a b - (a - b)| ≤ u * |a - b|)
    (hcore : ∀ y, -((1 + u) * R) ≤ y → y ≤ 0 → |fe y - exp y| ≤ εc * exp y + ηc)
    {a b : ℝ} (hab : a ≤ b) (hR : b - a ≤ R) :
    |fe (fsub a b) - exp (a - b)| ≤ ((1 + εc) * exp (u * R) - 1) * exp (a - b) + ηc := by
  set y := a - b with hyd
  set d := fsub a b
  have hy0 : y ≤ 0 := by rw [hyd]; linarith
  have hs := hsub a b
  rw [abs_of_nonpos hy0] at hs
  have hd1 := le_abs_self (d - y)
  have hd2 := neg_abs_le (d - y)
  have hd0 : d ≤ 0 := by nlinarith
  have hdR : -((1 + u) * R) ≤ d := by nlinarith
  have hc := hcore d hdR hd0
  have hey := exp_pos y
  have tri : |fe d - exp y| ≤ |fe d - exp d| + |exp d - exp y| := by
    calc _ = |(fe d - exp d) + (exp d - exp y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hdy : |d - y| ≤ u * R := hs.trans (mul_le_mul_of_nonneg_left (by rw [hyd]; linarith) hu)
  have e1 : exp d = exp y * exp (d - y) := by rw [← exp_add]; ring_nf
  have e2 : |exp d - exp y| ≤ exp y * (exp (u * R) - 1) := by
    have : exp d - exp y = exp y * (exp (d - y) - 1) := by rw [e1]; ring
    rw [this, abs_mul, abs_of_pos hey]
    apply mul_le_mul_of_nonneg_left _ hey.le
    exact (abs_exp_sub_one_le _).trans (by linarith [exp_le_exp.2 hdy])
  have e3 : exp d ≤ exp y * exp (u * R) := by
    rw [e1]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 ((le_abs_self _).trans hdy)) hey.le
  have e4 : εc * exp d ≤ εc * (exp y * exp (u * R)) := mul_le_mul_of_nonneg_left e3 hεc
  have e6 : ((1 + εc) * exp (u * R) - 1) * exp y = εc * (exp y * exp (u * R)) + exp y * (exp (u * R) - 1) := by
    ring
  linarith

/-- Any row, with a cap `Rc`: above it both values are below `exp(-(1 - u) Rc)`. -/
theorem E_of_core {u εc ηc R Rc : ℝ} {fe : ℝ → ℝ} {fsub : ℝ → ℝ → ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hεc : 0 ≤ εc) (hηc : 0 ≤ ηc) (hRc : 0 ≤ Rc)
    (hsub : ∀ a b, |fsub a b - (a - b)| ≤ u * |a - b|)
    (hcore : ∀ y, -((1 + u) * R) ≤ y → y ≤ 0 → |fe y - exp y| ≤ εc * exp y + ηc)
    {a b : ℝ} (hab : a ≤ b) (hR : b - a ≤ R) :
    |fe (fsub a b) - exp (a - b)| ≤
      ((1 + εc) * exp (u * Rc) - 1) * exp (a - b) + (ηc + (2 + εc) * exp (-(1 - u) * Rc)) := by
  set y := a - b with hyd
  set d := fsub a b
  have hy0 : y ≤ 0 := by rw [hyd]; linarith
  have hs := hsub a b
  rw [abs_of_nonpos hy0] at hs
  have hd1 := le_abs_self (d - y)
  have hd2 := neg_abs_le (d - y)
  have hd0 : d ≤ 0 := by nlinarith
  have hdR : -((1 + u) * R) ≤ d := by nlinarith
  have hc := hcore d hdR hd0
  have hey := exp_pos y
  have hed := exp_pos d
  have hX : 0 ≤ exp (-(1 - u) * Rc) := (exp_pos _).le
  have hq : 1 ≤ exp (u * Rc) := one_le_exp (by positivity)
  have hfirst : 0 ≤ ((1 + εc) * exp (u * Rc) - 1) * exp y := by
    apply mul_nonneg _ hey.le; nlinarith
  have tri : |fe d - exp y| ≤ |fe d - exp d| + |exp d - exp y| := by
    calc _ = |(fe d - exp d) + (exp d - exp y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rcases le_or_gt (-y) Rc with h | h
  · -- the subtraction's error moves the exponent by at most u Rc
    have hdy : |d - y| ≤ u * Rc := hs.trans (mul_le_mul_of_nonneg_left h hu)
    have e1 : exp d = exp y * exp (d - y) := by rw [← exp_add]; ring_nf
    have e2 : |exp d - exp y| ≤ exp y * (exp (u * Rc) - 1) := by
      have : exp d - exp y = exp y * (exp (d - y) - 1) := by rw [e1]; ring
      rw [this, abs_mul, abs_of_pos hey]
      apply mul_le_mul_of_nonneg_left _ hey.le
      exact (abs_exp_sub_one_le _).trans (by linarith [exp_le_exp.2 hdy])
    have e3 : exp d ≤ exp y * exp (u * Rc) := by
      rw [e1]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 ((le_abs_self _).trans hdy)) hey.le
    have e4 : εc * exp d ≤ εc * (exp y * exp (u * Rc)) := mul_le_mul_of_nonneg_left e3 hεc
    have e5 : 0 ≤ (2 + εc) * exp (-(1 - u) * Rc) := mul_nonneg (by linarith) hX
    have e6 : ((1 + εc) * exp (u * Rc) - 1) * exp y = εc * (exp y * exp (u * Rc)) + exp y * (exp (u * Rc) - 1) := by
      ring
    linarith
  · -- both values are below exp(-(1 - u) Rc)
    have k1 : d ≤ -(1 - u) * Rc := by nlinarith
    have k2 : exp d ≤ exp (-(1 - u) * Rc) := exp_le_exp.2 k1
    have k3 : exp y ≤ exp (-(1 - u) * Rc) := exp_le_exp.2 (by nlinarith)
    have k4 : |exp d - exp y| ≤ exp d + exp y := by
      rw [abs_le]; constructor <;> linarith
    have k5 : εc * exp d ≤ εc * exp (-(1 - u) * Rc) := mul_le_mul_of_nonneg_left k2 hεc
    nlinarith

end ErrBounds
