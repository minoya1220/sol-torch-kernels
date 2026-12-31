import Sol.Cmp16APaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the 16-bit comparison kernels' integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.Cmp16A
open Sol.Cmp16A.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (8 * W) 8 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * W) 16

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 8 * r
  | n17 = 8 * r
  | n28 = q * so
  | n29 = o + q * so
  | n31 = 0
  | n33 = 0
  | n34 = o + q * so
  | n36 = o + q * so
  | n37 = 0
  | n38 = 8 * r
  | n39 = 0
  | n40 = 8 * r + 8
  | n42 = n
  | n43 = if n < 8 * r + 8 then 1 else 0
  | n44 = if n < 8 * r + 8 then 1 else 0
  | n47 = q * sb
  | n49 = 2 * (q * sb)
  | n50 = b + 2 * (q * sb)
  | n51 = 16 * r
  | n52 = b + 2 * (q * sb) + 16 * r
  | n54 = 0
  | n55 = 0
  | n56 = o + q * so + 8 * r
  | n58 = o + q * so + 8 * r + 7
  | n59 = o + q * so + 8 * r
  | n61 = o + q * so + 8 * r + 4
  | n64 = q * sa
  | n65 = 2 * (q * sa)
  | n66 = a + 2 * (q * sa)
  | n67 = b + 2 * (q * sb) + 16 * r + 4
  | n68 = b + 2 * (q * sb) + 16 * r + 8
  | n70 = b + 2 * (q * sb) + 16 * r + 12
  | n71 = if n ≤ 8 * r then 1 else 0
  | n72 = if n ≤ 8 * r then 1 else 0
  | n74 = 0
  | n75 = 8 * r + 1
  | n76 = if n ≤ 8 * r + 1 then 1 else 0
  | n77 = if n ≤ 8 * r + 1 then 1 else 0
  | n79 = 0
  | n80 = 8 * r + 2
  | n81 = if n ≤ 8 * r + 2 then 1 else 0
  | n82 = if n ≤ 8 * r + 2 then 1 else 0
  | n84 = 0
  | n85 = 8 * r + 3
  | n86 = if n ≤ 8 * r + 3 then 1 else 0
  | n87 = if n ≤ 8 * r + 3 then 1 else 0
  | n89 = 0
  | n90 = 8 * r + 4
  | n91 = if n ≤ 8 * r + 4 then 1 else 0
  | n92 = if n ≤ 8 * r + 4 then 1 else 0
  | n94 = 0
  | n96 = 8 * r + 5
  | n97 = if n ≤ 8 * r + 5 then 1 else 0
  | n98 = if n ≤ 8 * r + 5 then 1 else 0
  | n100 = 0
  | n102 = 8 * r + 6
  | n103 = if n ≤ 8 * r + 6 then 1 else 0
  | n104 = if n ≤ 8 * r + 6 then 1 else 0
  | n106 = 0
  | n107 = 8 * r + 7
  | n108 = if n ≤ 8 * r + 7 then 1 else 0
  | n109 = if n ≤ 8 * r + 7 then 1 else 0
  | n110 = o + q * so + 8 * r + 1
  | n111 = b + 2 * (q * sb) + 16 * r + 2
  | n112 = o + q * so + 8 * r + 2
  | n113 = o + q * so + 8 * r + 3
  | n114 = b + 2 * (q * sb) + 16 * r + 6
  | n115 = o + q * so + 8 * r + 4
  | n116 = o + q * so + 8 * r + 5
  | n118 = b + 2 * (q * sb) + 16 * r + 10
  | n119 = o + q * so + 8 * r + 6
  | n120 = o + q * so + 8 * r + 7
  | n121 = b + 2 * (q * sb) + 16 * r + 14

end Sol.Cmp16A
