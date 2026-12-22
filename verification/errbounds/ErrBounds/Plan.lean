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

theorem lsum_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (xs : List ℝ) : 0 ≤ lsum g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [lsum_cons]; linarith [hg x]

theorem one_le_pow_of_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 1 ≤ (1 + u) ^ k :=
  one_le_pow₀ (by linarith)

theorem pow_mono_of_nonneg {u : ℝ} (hu : 0 ≤ u) {j k : ℕ} (h : j ≤ k) : (1 + u) ^ j ≤ (1 + u) ^ k :=
  pow_le_pow_right₀ (by linarith) h

end ErrBounds
