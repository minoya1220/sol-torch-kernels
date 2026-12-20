import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Abel
open Finset

namespace Sol.ShflTree
variable {α : Type} [AddCommMonoid α]

/-- One butterfly round with lane mask `k`, as the kernel's `shfl.sync.bfly` then `add.f32`:
lane `l` adds lane `l ^ k`'s value to its own. -/
def round (k : Nat) (f : Nat → α) : Nat → α := fun l => f (l ^^^ k) + f l

def butterfly (f : Nat → α) : Nat → α := round 16 (round 8 (round 4 (round 2 (round 1 f))))

theorem butterfly_eq_sum (f : Nat → α) (l : Nat) (hl : l < 32) :
    butterfly f l = ∑ i ∈ range 32, f i := by
  interval_cases l <;> simp [butterfly, round, sum_range_succ] <;> abel
end Sol.ShflTree
