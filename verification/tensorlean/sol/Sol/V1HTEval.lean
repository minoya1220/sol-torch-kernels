import Sol.V1HTPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.V1HT
open Sol.V1HT.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (2 * W) 2 ∧ RowOk a 2 q Q sa (2 * W) 1 ∧ RowOk b 2 q Q sb (2 * W) 1 ∧
    RowOk e 2 q Q se (2 * W) 1

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 36 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 36 rfl rfl rfl).2.1
theorem e27 (h : FACTS) : n27.eval ENV = some q := (h.1.eval 36 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 0
  | n18 = if n ≤ r then 1 else 0
  | n19 = if n ≤ r then 1 else 0
  | n29 = q * so
  | n30 = q * so
  | n31 = r
  | n32 = q * so + r
  | n33 = 2 * (q * so) + 2 * r
  | n34 = o + 2 * (q * so) + 2 * r
  | n37 = q * sa
  | n38 = q * sa
  | n39 = q * sa + r
  | n40 = 2 * (q * sa) + 2 * r
  | n41 = a + 2 * (q * sa) + 2 * r
  | n44 = q * sb
  | n45 = q * sb
  | n46 = q * sb + r
  | n47 = 2 * (q * sb) + 2 * r
  | n48 = b + 2 * (q * sb) + 2 * r
  | n51 = q * se
  | n52 = q * se
  | n53 = q * se + r
  | n54 = 2 * (q * se) + 2 * r
  | n55 = e + 2 * (q * se) + 2 * r

end Sol.V1HT
