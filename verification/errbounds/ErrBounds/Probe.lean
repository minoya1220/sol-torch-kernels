import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
example (a b : ℝ) (h : 0 ≤ a) : a * b ^ 2 ≥ 0 := by positivity
