import ErrBounds.Plan

/-!
# Float sums along a plan

`fsum add P` is the sum the plan computes when every addition is `add`, the float add. The
model of `add` is the standard one: the result is the exact sum times `1 + δ` with `|δ| ≤ u`.
For float32 round to nearest `u = 2⁻²⁴`. The model holds whenever no sum overflows; a sum that
lands in the subnormal range is exact, so underflow needs no extra term.

`fsum_err`: `|fsum P - ∑ xᵢ| ≤ ((1 + u) ^ height P - 1) · ∑ |xᵢ|`, the classical bound for a
summation tree (Higham, Accuracy and Stability of Numerical Algorithms, §4.2) for any plan.

`fmean_err` adds the mean's finish, `s * (1 / n)`, with a correctly rounded reciprocal and a
multiply whose underflow costs at most an absolute `η`.
-/

namespace ErrBounds

/-- `add` rounds every exact sum with relative error at most `u`. -/
def RelAdd (u : ℝ) (add : ℝ → ℝ → ℝ) : Prop := ∀ a b, |add a b - (a + b)| ≤ u * |a + b|

theorem RelAdd.zero {u : ℝ} {add : ℝ → ℝ → ℝ} (h : RelAdd u add) (a b : ℝ) :
    |add a b - (a + b)| ≤ u * |a + b| + 0 := by simpa using h a b

/-- `mul` rounds every exact product with relative error at most `u`, plus an absolute `η`
for results in the subnormal range (`η = 2⁻¹⁵⁰` for float32 round to nearest). -/
def RelMul (u η : ℝ) (mul : ℝ → ℝ → ℝ) : Prop := ∀ a b, |mul a b - a * b| ≤ u * |a * b| + η

/-- The sum the plan computes: each chain folds its elements into 0 in order, as the kernel's
`update` does from `init`, and each merge adds the two states. -/
def fsum (add : ℝ → ℝ → ℝ) : Plan → ℝ
  | .chain xs => xs.foldl add 0
  | .node l r => add (fsum add l) (fsum add r)

variable {u : ℝ} {add : ℝ → ℝ → ℝ}

/-- One rounded addition on top of earlier error: if `s` is within `(q - 1) A` of `s0` and
`|s0| ≤ A`, then `add s x` is within `(q (1 + u) - 1)(A + |x|)` of `s0 + x`. -/
theorem add_step (hu : 0 ≤ u) (ha : RelAdd u add) {s s0 A x q : ℝ} (hq : 1 ≤ q) (h0 : |s0| ≤ A)
    (h : |s - s0| ≤ (q - 1) * A) : |add s x - (s0 + x)| ≤ (q * (1 + u) - 1) * (A + |x|) := by
  have he : |s + x - (s0 + x)| ≤ (q - 1) * (A + |x|) := by
    rw [add_sub_add_right_eq_sub]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) (by linarith))
  linarith [round_step (B := A + |x|) hu (ha.zero s x) he (by tri [h0, le_refl |x|])]

/-- A serial chain of additions. -/
theorem chain_err (hu : 0 ≤ u) (ha : RelAdd u add) :
    ∀ (xs : List ℝ) (s s0 A : ℝ) (j : ℕ), |s0| ≤ A → |s - s0| ≤ ((1 + u) ^ j - 1) * A →
      |xs.foldl add s - (s0 + xs.sum)| ≤ ((1 + u) ^ (j + xs.length) - 1) * (A + lsum abs xs)
  | [], s, s0, A, j, _, h => by simpa using h
  | x :: xs, s, s0, A, j, h0, h => by
    have := chain_err hu ha xs (add s x) (s0 + x) (A + |x|) (j + 1) ((abs_add_le _ _).trans (by linarith))
      (by rw [pow_succ]; exact add_step hu ha (one_le_pow_of_nonneg hu j) h0 h)
    simpa [add_assoc, add_comm 1] using this

/-- The error of a plan's float sum. -/
theorem fsum_err (hu : 0 ≤ u) (ha : RelAdd u add) :
    ∀ P : Plan, |fsum add P - P.elems.sum| ≤ ((1 + u) ^ P.height - 1) * lsum abs P.elems
  | .chain xs => by
    have := chain_err hu ha xs 0 0 0 0 (by simp) (by simp)
    simpa [fsum] using this
  | .node l r => by
    have hl := fsum_err hu ha l
    have hr := fsum_err hu ha r
    have q1 := one_le_pow_of_nonneg hu (max l.height r.height)
    have Al := lsum_nonneg abs_nonneg l.elems
    have Ar := lsum_nonneg abs_nonneg r.elems
    have hl' := hl.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_mono_of_nonneg hu (le_max_left _ r.height)) 1) Al)
    have hr' := hr.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_mono_of_nonneg hu (le_max_right l.height _)) 1) Ar)
    -- the two states together are within (q - 1)(Al + Ar) of the exact sum
    have hs : |(fsum add l + fsum add r) - (l.elems.sum + r.elems.sum)| ≤
        ((1 + u) ^ max l.height r.height - 1) * (lsum abs l.elems + lsum abs r.elems) := by tri [hl', hr']
    have := round_step (B := lsum abs l.elems + lsum abs r.elems) hu (ha.zero (fsum add l) (fsum add r)) hs
      (by tri [abs_sum_le l.elems, abs_sum_le r.elems])
    simp only [Plan.elems_node, List.sum_append, lsum_append, Plan.height_node, fsum, pow_succ]
    linarith

/-- The mean's finish: `mul s r` with `r` the computed `1 / n`, correctly rounded. -/
theorem fmean_err (hu : 0 ≤ u) (ha : RelAdd u add) {η : ℝ} {mul : ℝ → ℝ → ℝ} (hm : RelMul u η mul)
    {n r : ℝ} (hn : 0 < n) (hr : |r - 1 / n| ≤ u / n) (P : Plan) :
    |mul (fsum add P) r - P.elems.sum / n| ≤ ((1 + u) ^ (P.height + 2) - 1) * (lsum abs P.elems / n) + η := by
  have hs := fsum_err hu ha P
  set S := P.elems.sum
  set A := lsum abs P.elems
  set q := (1 + u) ^ P.height
  set s := fsum add P
  have q1 : 1 ≤ q := one_le_pow_of_nonneg hu _
  have hA : 0 ≤ A := lsum_nonneg (fun x => abs_nonneg x) _
  have habs : |S| ≤ A := abs_sum_le _
  have hr1 : |r| ≤ (1 + u) / n := by
    have := abs_le_of_sub hr
    rw [abs_of_pos (by positivity : 0 < 1 / n)] at this
    rwa [add_div]
  -- s r against S / n
  have hsr : |s * r - S / n| ≤ (q * (1 + u) - 1) * (A / n) := by
    have e : s * r - S / n = (s - S) * r + S * (r - 1 / n) := by ring
    have b : (q - 1) * A * ((1 + u) / n) + A * (u / n) = (q * (1 + u) - 1) * (A / n) := by ring
    rw [e, ← b]
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_le hs hr1) (abs_mul_le habs hr))
  have := round_step hu (hm s r) hsr
    (show |S / n| ≤ A / n by rw [abs_div, abs_of_pos hn]; exact div_le_div_of_nonneg_right habs hn.le)
  rw [pow_add]
  linarith
