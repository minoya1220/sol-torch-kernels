import Sol.B16APaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.B16A
open Sol.B16A.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * W) 1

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
  | n30 = 2 * (q * so)
  | n31 = o + 2 * (q * so)
  | n32 = (o + 2 * (q * so)) / 2
  | n34 = 0
  | n36 = 0
  | n37 = (o + 2 * (q * so)) / 2
  | n39 = (o + 2 * (q * so)) / 2
  | n40 = 0
  | n41 = 8 * r
  | n42 = 0
  | n43 = 8 * r + 8
  | n45 = n
  | n46 = if n < 8 * r + 8 then 1 else 0
  | n47 = if n < 8 * r + 8 then 1 else 0
  | n50 = q * sa
  | n51 = 2 * (q * sa)
  | n52 = a + 2 * (q * sa)
  | n53 = 16 * r
  | n54 = a + 2 * (q * sa) + 16 * r
  | n56 = 0
  | n57 = 0
  | n58 = o + 2 * (q * so) + 16 * r
  | n59 = o + 2 * (q * so) + 16 * r + 14
  | n61 = o + 2 * (q * so) + 16 * r
  | n63 = o + 2 * (q * so) + 16 * r + 4
  | n64 = o + 2 * (q * so) + 16 * r + 8
  | n66 = o + 2 * (q * so) + 16 * r + 12
  | n69 = q * sb
  | n70 = 2 * (q * sb)
  | n71 = b + 2 * (q * sb)
  | n72 = a + 2 * (q * sa) + 16 * r + 4
  | n73 = a + 2 * (q * sa) + 16 * r + 8
  | n74 = a + 2 * (q * sa) + 16 * r + 12
  | n75 = if n ≤ 8 * r then 1 else 0
  | n76 = if n ≤ 8 * r then 1 else 0
  | n78 = 0
  | n79 = 8 * r + 1
  | n80 = if n ≤ 8 * r + 1 then 1 else 0
  | n81 = if n ≤ 8 * r + 1 then 1 else 0
  | n83 = 0
  | n84 = 8 * r + 2
  | n85 = if n ≤ 8 * r + 2 then 1 else 0
  | n86 = if n ≤ 8 * r + 2 then 1 else 0
  | n88 = 0
  | n89 = 8 * r + 3
  | n90 = if n ≤ 8 * r + 3 then 1 else 0
  | n91 = if n ≤ 8 * r + 3 then 1 else 0
  | n93 = 0
  | n94 = 8 * r + 4
  | n95 = if n ≤ 8 * r + 4 then 1 else 0
  | n96 = if n ≤ 8 * r + 4 then 1 else 0
  | n98 = 0
  | n100 = 8 * r + 5
  | n101 = if n ≤ 8 * r + 5 then 1 else 0
  | n102 = if n ≤ 8 * r + 5 then 1 else 0
  | n104 = 0
  | n106 = 8 * r + 6
  | n107 = if n ≤ 8 * r + 6 then 1 else 0
  | n108 = if n ≤ 8 * r + 6 then 1 else 0
  | n110 = 0
  | n112 = 8 * r + 7
  | n113 = if n ≤ 8 * r + 7 then 1 else 0
  | n114 = if n ≤ 8 * r + 7 then 1 else 0
  | n115 = o + 2 * (q * so) + 16 * r + 2
  | n116 = a + 2 * (q * sa) + 16 * r + 2
  | n117 = o + 2 * (q * so) + 16 * r + 4
  | n118 = o + 2 * (q * so) + 16 * r + 6
  | n119 = a + 2 * (q * sa) + 16 * r + 6
  | n120 = o + 2 * (q * so) + 16 * r + 8
  | n122 = o + 2 * (q * so) + 16 * r + 10
  | n123 = a + 2 * (q * sa) + 16 * r + 10
  | n124 = o + 2 * (q * so) + 16 * r + 12

end Sol.B16A
