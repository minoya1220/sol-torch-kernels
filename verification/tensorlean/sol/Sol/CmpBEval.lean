import Sol.CmpBPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the fp32 comparison kernel's integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.CmpB
open Sol.CmpB.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (4 * W) 4 ∧ RowOk a 4 q Q sa (16 * W) 16 ∧
    RowOk b 4 q Q sb (16 * W) 16

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 4 * r
  | n17 = 4 * r
  | n28 = q * so
  | n29 = o + q * so
  | n31 = 0
  | n33 = 0
  | n34 = o + q * so
  | n36 = o + q * so
  | n37 = 0
  | n38 = 4 * r
  | n39 = 0
  | n41 = 4 * r + 4
  | n43 = n
  | n44 = if n < 4 * r + 4 then 1 else 0
  | n45 = if n < 4 * r + 4 then 1 else 0
  | n48 = q * sa
  | n49 = 4 * (q * sa)
  | n50 = a + 4 * (q * sa)
  | n51 = 16 * r
  | n52 = a + 4 * (q * sa) + 16 * r
  | n54 = 0
  | n55 = 0
  | n56 = o + q * so + 4 * r
  | n58 = o + q * so + 4 * r + 3
  | n59 = o + q * so + 4 * r
  | n60 = a + 4 * (q * sa) + 16 * r + 8
  | n63 = q * sb
  | n64 = 4 * (q * sb)
  | n65 = b + 4 * (q * sb)
  | n66 = if n ≤ 4 * r then 1 else 0
  | n67 = if n ≤ 4 * r then 1 else 0
  | n69 = 0
  | n70 = 4 * r + 1
  | n71 = if n ≤ 4 * r + 1 then 1 else 0
  | n72 = if n ≤ 4 * r + 1 then 1 else 0
  | n74 = 0
  | n75 = 4 * r + 2
  | n76 = if n ≤ 4 * r + 2 then 1 else 0
  | n77 = if n ≤ 4 * r + 2 then 1 else 0
  | n79 = 0
  | n80 = 4 * r + 3
  | n81 = if n ≤ 4 * r + 3 then 1 else 0
  | n82 = if n ≤ 4 * r + 3 then 1 else 0
  | n83 = o + q * so + 4 * r + 1
  | n84 = a + 4 * (q * sa) + 16 * r + 4
  | n85 = o + q * so + 4 * r + 2
  | n86 = o + q * so + 4 * r + 3
  | n87 = a + 4 * (q * sa) + 16 * r + 12

end Sol.CmpB
