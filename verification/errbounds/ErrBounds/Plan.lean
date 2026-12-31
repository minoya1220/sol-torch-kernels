import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Plans: the order in which a kernel combines a row's elements

A reduction kernel folds each element into a state along short serial chains, then merges the
chains' states in a binary tree. A `Plan` records that order and nothing else: which elements
each chain folds, in which order, and which states merge with which. The error theorems in
`ErrBounds.Sum` and `ErrBounds.Softmax` hold for every plan, with a bound that grows with the
plan's height; `ErrBounds.Kernel` builds the plan of the CuTe reduction kernel
(`src/sol_kernels/reduction.py`) and bounds its height.
-/

namespace ErrBounds

/-- A serial chain of elements, folded into a fresh state in list order, or the merge of two
plans' states (left state first). -/
inductive Plan
  | chain (xs : List ℝ)
  | node (l r : Plan)

namespace Plan

/-- The elements a plan folds, in order. -/
def elems : Plan → List ℝ
  | chain xs => xs
  | node l r => l.elems ++ r.elems

/-- The longest path of operations from an element to the result: a chain of k elements takes
k folds, a merge one more than its deeper side. -/
def height : Plan → ℕ
  | chain xs => xs.length
  | node l r => max l.height r.height + 1

@[simp] theorem elems_chain (xs : List ℝ) : (chain xs).elems = xs := rfl
@[simp] theorem elems_node (l r : Plan) : (node l r).elems = l.elems ++ r.elems := rfl
@[simp] theorem height_chain (xs : List ℝ) : (chain xs).height = xs.length := rfl
@[simp] theorem height_node (l r : Plan) : (node l r).height = max l.height r.height + 1 := rfl

end Plan

/-- `∑ g` over a list. -/
def lsum (g : ℝ → ℝ) (xs : List ℝ) : ℝ := (xs.map g).sum

@[simp] theorem lsum_nil (g : ℝ → ℝ) : lsum g [] = 0 := rfl
@[simp] theorem lsum_cons (g : ℝ → ℝ) (x : ℝ) (xs : List ℝ) : lsum g (x :: xs) = g x + lsum g xs := by
  simp [lsum]
@[simp] theorem lsum_append (g : ℝ → ℝ) (xs ys : List ℝ) : lsum g (xs ++ ys) = lsum g xs + lsum g ys := by
  simp [lsum]

theorem lsum_id (L : List ℝ) : lsum (fun y => y) L = L.sum := by simp [lsum]

theorem lsum_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (xs : List ℝ) : 0 ≤ lsum g xs :=
  List.sum_nonneg (by simpa [lsum] using fun x _ => hg x)

theorem abs_sum_le (xs : List ℝ) : |xs.sum| ≤ lsum abs xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons, lsum_cons]; exact (abs_add_le _ _).trans (by linarith)

/-! ## Errors, one step at a time -/

/-- `tri [h₁, …]` proves `|x| ≤ b` from bounds `hᵢ : |xᵢ| ≤ bᵢ` when `x` is a linear combination of the `xᵢ`: the
triangle inequality, with `linarith` finding the split. -/
syntax "tri" " [" term,* "]" : tactic
macro_rules
  | `(tactic| tri [$hs,*]) => do
    let lo ← hs.getElems.mapM fun h => `((abs_le.1 $h).1)
    let hi ← hs.getElems.mapM fun h => `((abs_le.1 $h).2)
    `(tactic| (refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [$[$(lo ++ hi)],*]))

theorem abs_le_of_sub {a b e : ℝ} (h : |a - b| ≤ e) : |a| ≤ |b| + e := by
  have := abs_sub_abs_le_abs_sub a b; linarith

theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- One rounded operation on top of earlier error: `f` rounds `a`, which is within `e` of the exact `b`. -/
theorem round_step {u η f a b e B : ℝ} (hu : 0 ≤ u) (h : |f - a| ≤ u * |a| + η) (he : |a - b| ≤ e) (hb : |b| ≤ B) :
    |f - b| ≤ e + u * (B + e) + η := by
  have := mul_le_mul_of_nonneg_left ((abs_le_of_sub he).trans (add_le_add_left hb e)) hu
  tri [h, he]

theorem one_le_pow_of_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 1 ≤ (1 + u) ^ k :=
  one_le_pow₀ (by linarith)

theorem pow_mono_of_nonneg {u : ℝ} (hu : 0 ≤ u) {j k : ℕ} (h : j ≤ k) : (1 + u) ^ j ≤ (1 + u) ^ k :=
  pow_le_pow_right₀ (by linarith) h

end ErrBounds
