import Sol.F32OPaths
import Sol.NodeEval2
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. `node_values` finds and proves the value of
each recorded term: the rows' first bytes, the tests that choose the path, and the addresses.
-/

namespace Sol.F32O
open IntEval

/-- Row `q`'s offset in elements for outer strides `s0`, `s1`. -/
def off (S0 s0 s1 q : ℤ) : ℤ := (q % S0) * s0 + (q / S0) * s1

variable {cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧
    (0 ≤ a ∧ 0 ≤ off S0 sa0 sa1 q ∧ off S0 sa0 sa1 q ≤ ((S0 - 1) * sa0 + Q / S0 * sa1) ∧
    ((S0 - 1) * sa0 + Q / S0 * sa1) < 2 ^ 31 ∧ a + 4 * ((S0 - 1) * sa0 + Q / S0 * sa1) + 16 * W + 64 < 2 ^ 62 ∧
    (a + 4 * off S0 sa0 sa1 q) % 16 = 0) ∧
    (0 ≤ b ∧ 0 ≤ off S0 sb0 sb1 q ∧ off S0 sb0 sb1 q ≤ ((S0 - 1) * sb0 + Q / S0 * sb1) ∧
    ((S0 - 1) * sb0 + Q / S0 * sb1) < 2 ^ 31 ∧ b + 4 * ((S0 - 1) * sb0 + Q / S0 * sb1) + 16 * W + 64 < 2 ^ 62 ∧
    (b + 4 * off S0 sb0 sb1 q) % 16 = 0) ∧ 1 ≤ S0 ∧ S0 < 2 ^ 31 ∧ so1 = S0 * so ∧ 0 ≤ sa0 ∧ sa0 < 2 ^ 31 ∧ 0 ≤ sa1 ∧
    sa1 < 2 ^ 31 ∧ 0 ≤ sb0 ∧ sb0 < 2 ^ 31 ∧ 0 ≤ sb1 ∧ sb1 < 2 ^ 31 ∧ 0 ≤ so ∧ so < 2 ^ 31 ∧ 0 ≤ so1 ∧ so1 < 2 ^ 31

local notation "ENV" => Params.env (params a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1

theorem eT (h : FACTS) : N.nT.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem eR (h : FACTS) : N.nR.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem eQ (h : FACTS) : N.nQ.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

theorem eO (h : FACTS) : N.nO.eval ENV = some (q * so) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := so) (s1 := so1) (o := 36) (eQ h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [he]; linear_combination so * Int.emod_add_ediv_mul q S0) (by omega)
theorem eA (h : FACTS) : N.nA.eval ENV = some (off S0 sa0 sa1 q) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := sa0) (s1 := sa1) (o := 36) (eQ h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega)
theorem eB (h : FACTS) : N.nB.eval ENV = some (off S0 sb0 sb1 q) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := sb0) (s1 := sb1) (o := 36) (eQ h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega)

node_values (h : FACTS) in ENV

end Sol.F32O
