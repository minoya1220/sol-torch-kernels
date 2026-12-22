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
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  have hx := abs_nonneg x
  have e0 := abs_nonneg (s - s0)
  have he : |s - s0| ≤ (q - 1) * (A + |x|) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have t1 : |s + x| ≤ |s0 + x| + |s - s0| := by
    calc |s + x| = |(s0 + x) + (s - s0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have t2 : |s0 + x| ≤ A + |x| := (abs_add_le _ _).trans (by linarith)
  have t3 : |add s x - (s0 + x)| ≤ |add s x - (s + x)| + |s - s0| := by
    calc |add s x - (s0 + x)| = |(add s x - (s + x)) + (s - s0)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have t4 := ha s x
  have t5 : u * |s + x| ≤ u * (A + |x|) + u * |s - s0| := by nlinarith
  have t6 : u * |s - s0| ≤ u * ((q - 1) * (A + |x|)) := mul_le_mul_of_nonneg_left he hu
  nlinarith

/-- A serial chain of additions. -/
theorem chain_err (hu : 0 ≤ u) (ha : RelAdd u add) :
    ∀ (xs : List ℝ) (s s0 A : ℝ) (j : ℕ), |s0| ≤ A → |s - s0| ≤ ((1 + u) ^ j - 1) * A →
      |xs.foldl add s - (s0 + xs.sum)| ≤ ((1 + u) ^ (j + xs.length) - 1) * (A + lsum abs xs)
  | [], s, s0, A, j, _, h => by simpa using h
  | x :: xs, s, s0, A, j, h0, h => by
    have q1 := one_le_pow_of_nonneg hu j
    have key := add_step hu ha (x := x) q1 h0 h
    have h0' : |s0 + x| ≤ A + |x| := (abs_add_le _ _).trans (by linarith)
    have := chain_err hu ha xs (add s x) (s0 + x) (A + |x|) (j + 1) h0' (by rw [pow_succ]; exact key)
    simp only [List.foldl_cons, List.sum_cons, List.length_cons, lsum_cons]
    have e1 : j + 1 + xs.length = j + (xs.length + 1) := by omega
    rw [e1] at this
    calc _ = |List.foldl add (add s x) xs - (s0 + x + xs.sum)| := by ring_nf
      _ ≤ _ := this
      _ = _ := by ring_nf

/-- The error of a plan's float sum. -/
theorem fsum_err (hu : 0 ≤ u) (ha : RelAdd u add) :
    ∀ P : Plan, |fsum add P - P.elems.sum| ≤ ((1 + u) ^ P.height - 1) * lsum abs P.elems
  | .chain xs => by
    have := chain_err hu ha xs 0 0 0 0 (by simp) (by simp)
    simpa [fsum] using this
  | .node l r => by
    have hl := fsum_err hu ha l
    have hr := fsum_err hu ha r
    set h := max l.height r.height
    set q := (1 + u) ^ h
    have q1 : 1 ≤ q := one_le_pow_of_nonneg hu h
    have Al := lsum_nonneg (fun x => abs_nonneg x) l.elems
    have Ar := lsum_nonneg (fun x => abs_nonneg x) r.elems
    have hl' : |fsum add l - l.elems.sum| ≤ (q - 1) * lsum abs l.elems :=
      hl.trans (mul_le_mul_of_nonneg_right (by linarith [pow_mono_of_nonneg hu (le_max_left l.height r.height)]) Al)
    have hr' : |fsum add r - r.elems.sum| ≤ (q - 1) * lsum abs r.elems :=
      hr.trans (mul_le_mul_of_nonneg_right (by linarith [pow_mono_of_nonneg hu (le_max_right l.height r.height)]) Ar)
    have habs : ∀ ys : List ℝ, |ys.sum| ≤ lsum abs ys := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih => simp only [List.sum_cons, lsum_cons]; exact (abs_add_le _ _).trans (by linarith)
    -- the two states together are within (q - 1)(Al + Ar) of the exact sum
    have hs : |(fsum add l + fsum add r) - (l.elems.sum + r.elems.sum)| ≤
        (q - 1) * (lsum abs l.elems + lsum abs r.elems) := by
      calc _ = |(fsum add l - l.elems.sum) + (fsum add r - r.elems.sum)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith
    have h0 : |l.elems.sum + r.elems.sum| ≤ lsum abs l.elems + lsum abs r.elems :=
      (abs_add_le _ _).trans (by linarith [habs l.elems, habs r.elems])
    have hadd := ha (fsum add l) (fsum add r)
    simp only [Plan.elems_node, List.sum_append, lsum_append, Plan.height_node, fsum]
    rw [pow_succ]
    have t1 : |fsum add l + fsum add r| ≤ (lsum abs l.elems + lsum abs r.elems) +
        |(fsum add l + fsum add r) - (l.elems.sum + r.elems.sum)| := by
      calc _ = |(l.elems.sum + r.elems.sum) + ((fsum add l + fsum add r) - (l.elems.sum + r.elems.sum))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith
    have t3 : |add (fsum add l) (fsum add r) - (l.elems.sum + r.elems.sum)| ≤
        |add (fsum add l) (fsum add r) - (fsum add l + fsum add r)| +
        |(fsum add l + fsum add r) - (l.elems.sum + r.elems.sum)| := by
      calc _ = |(add (fsum add l) (fsum add r) - (fsum add l + fsum add r)) +
          ((fsum add l + fsum add r) - (l.elems.sum + r.elems.sum))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have t5 : u * |fsum add l + fsum add r| ≤ u * (lsum abs l.elems + lsum abs r.elems) +
        u * ((q - 1) * (lsum abs l.elems + lsum abs r.elems)) := by nlinarith
    nlinarith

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
  have habs : |S| ≤ A := by
    have : ∀ ys : List ℝ, |ys.sum| ≤ lsum abs ys := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih => simp only [List.sum_cons, lsum_cons]; exact (abs_add_le _ _).trans (by linarith)
    exact this _
  have hn' : 0 < 1 / n := by positivity
  have hr1 : |r| ≤ (1 + u) / n := by
    have : |r| ≤ |1 / n| + |r - 1 / n| := by
      calc |r| = |1 / n + (r - 1 / n)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos hn'] at this
    calc |r| ≤ 1 / n + u / n := by linarith
      _ = _ := by ring
  -- s r against S / n
  have hsr : |s * r - S / n| ≤ (q * (1 + u) - 1) * (A / n) := by
    have e : s * r - S / n = (s - S) * r + S * (r - 1 / n) := by ring
    have b1 : |(s - S) * r| ≤ (q - 1) * A * ((1 + u) / n) := by
      rw [abs_mul]; exact mul_le_mul hs hr1 (abs_nonneg _) (by nlinarith)
    have b2 : |S * (r - 1 / n)| ≤ A * (u / n) := by
      rw [abs_mul]; exact mul_le_mul habs hr (abs_nonneg _) hA
    rw [e]
    calc _ ≤ |(s - S) * r| + |S * (r - 1 / n)| := abs_add_le _ _
      _ ≤ (q - 1) * A * ((1 + u) / n) + A * (u / n) := by linarith
      _ = _ := by ring
  have hm1 := hm s r
  have t1 : |s * r| ≤ A / n + |s * r - S / n| := by
    have : |S / n| ≤ A / n := by rw [abs_div, abs_of_pos hn]; exact div_le_div_of_nonneg_right habs hn.le
    calc |s * r| = |S / n + (s * r - S / n)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have t3 : |mul s r - S / n| ≤ |mul s r - s * r| + |s * r - S / n| := by
    calc _ = |(mul s r - s * r) + (s * r - S / n)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hAn : 0 ≤ A / n := by positivity
  have t5 : u * |s * r| ≤ u * (A / n) + u * ((q * (1 + u) - 1) * (A / n)) := by nlinarith
  rw [pow_add]
  nlinarith
