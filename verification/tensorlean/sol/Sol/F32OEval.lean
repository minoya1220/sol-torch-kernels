import Sol.F32OPaths
import Sol.NodeEval2
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32O
open Sol.F32O.N IntEval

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

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

theorem e36 (h : FACTS) : n36.eval ENV = some (q * so) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := so) (s1 := so1) (o := 36) (e26 h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [he]; linear_combination so * Int.emod_add_ediv_mul q S0) (by omega)
theorem e58 (h : FACTS) : n58.eval ENV = some (off S0 sa0 sa1 q) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := sa0) (s1 := sa1) (o := 36) (e26 h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega)
theorem e70 (h : FACTS) : n70.eval ENV = some (off S0 sb0 sb1 q) := by
  have bounds := h; simp only [Facts, ThreadOk, RowOk] at bounds
  have he : so1 = S0 * so := by omega
  exact offT_eval (S := S0) (s0 := sb0) (s1 := sb1) (o := 36) (e26 h) rfl (eval_var' _ rfl) (eval_var' _ rfl) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl (by omega)

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 4 * r
  | n17 = 4 * r
  | n38 = 4 * (q * so)
  | n39 = o + 4 * (q * so)
  | n40 = (o + 4 * (q * so)) / 4
  | n42 = 0
  | n43 = (o + 4 * (q * so)) / 4
  | n45 = (o + 4 * (q * so)) / 4
  | n46 = 0
  | n47 = 4 * r
  | n48 = 0
  | n49 = 4 * r + 4
  | n51 = n
  | n52 = if n < 4 * r + 4 then 1 else 0
  | n53 = if n < 4 * r + 4 then 1 else 0
  | n59 = 4 * off S0 sa0 sa1 q
  | n60 = a + 4 * off S0 sa0 sa1 q
  | n61 = 16 * r
  | n62 = a + 16 * r + 4 * off S0 sa0 sa1 q
  | n64 = 0
  | n65 = 0
  | n71 = 4 * off S0 sb0 sb1 q
  | n72 = b + 4 * off S0 sb0 sb1 q
  | n73 = b + 16 * r + 4 * off S0 sb0 sb1 q
  | n74 = 0
  | n75 = 0
  | n76 = o + 4 * (q * so) + 16 * r
  | n77 = o + 4 * (q * so) + 16 * r + 12
  | n79 = o + 4 * (q * so) + 16 * r
  | n80 = o + 4 * (q * so) + 16 * r + 4
  | n81 = o + 4 * (q * so) + 16 * r + 8
  | n82 = o + 4 * (q * so) + 16 * r + 12
  | n83 = a + 16 * r + 4 * off S0 sa0 sa1 q + 8
  | n84 = b + 16 * r + 4 * off S0 sb0 sb1 q + 8
  | n85 = if n ≤ 4 * r then 1 else 0
  | n86 = if n ≤ 4 * r then 1 else 0
  | n88 = 0
  | n89 = 4 * r + 1
  | n90 = if n ≤ 4 * r + 1 then 1 else 0
  | n91 = if n ≤ 4 * r + 1 then 1 else 0
  | n93 = 0
  | n94 = 4 * r + 2
  | n95 = if n ≤ 4 * r + 2 then 1 else 0
  | n96 = if n ≤ 4 * r + 2 then 1 else 0
  | n98 = 0
  | n100 = 4 * r + 3
  | n101 = if n ≤ 4 * r + 3 then 1 else 0
  | n102 = if n ≤ 4 * r + 3 then 1 else 0
  | n103 = o + 4 * (q * so) + 16 * r + 4
  | n104 = a + 16 * r + 4 * off S0 sa0 sa1 q + 4
  | n105 = b + 16 * r + 4 * off S0 sb0 sb1 q + 4
  | n106 = o + 4 * (q * so) + 16 * r + 8
  | n107 = o + 4 * (q * so) + 16 * r + 12
  | n108 = a + 16 * r + 4 * off S0 sa0 sa1 q + 12
  | n109 = b + 16 * r + 4 * off S0 sb0 sb1 q + 12

end Sol.F32O
