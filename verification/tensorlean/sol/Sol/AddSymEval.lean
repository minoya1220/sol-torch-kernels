import Sol.AddSymPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the add kernel's integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.AddSym
open Sol.AddSym.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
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
  | n60 = q * sb
  | n61 = 2 * (q * sb)
  | n62 = b + 2 * (q * sb)
  | n63 = b + 2 * (q * sb) + 16 * r
  | n64 = 0
  | n65 = 0
  | n66 = o + 2 * (q * so) + 16 * r
  | n67 = o + 2 * (q * so) + 16 * r + 14
  | n69 = o + 2 * (q * so) + 16 * r
  | n71 = o + 2 * (q * so) + 16 * r + 4
  | n72 = o + 2 * (q * so) + 16 * r + 8
  | n74 = o + 2 * (q * so) + 16 * r + 12
  | n75 = a + 2 * (q * sa) + 16 * r + 4
  | n76 = a + 2 * (q * sa) + 16 * r + 8
  | n77 = a + 2 * (q * sa) + 16 * r + 12
  | n78 = b + 2 * (q * sb) + 16 * r + 4
  | n79 = b + 2 * (q * sb) + 16 * r + 8
  | n80 = b + 2 * (q * sb) + 16 * r + 12
  | n81 = if n ≤ 8 * r then 1 else 0
  | n82 = if n ≤ 8 * r then 1 else 0
  | n84 = 0
  | n85 = 8 * r + 1
  | n86 = if n ≤ 8 * r + 1 then 1 else 0
  | n87 = if n ≤ 8 * r + 1 then 1 else 0
  | n89 = 0
  | n90 = 8 * r + 2
  | n91 = if n ≤ 8 * r + 2 then 1 else 0
  | n92 = if n ≤ 8 * r + 2 then 1 else 0
  | n94 = 0
  | n95 = 8 * r + 3
  | n96 = if n ≤ 8 * r + 3 then 1 else 0
  | n97 = if n ≤ 8 * r + 3 then 1 else 0
  | n99 = 0
  | n100 = 8 * r + 4
  | n101 = if n ≤ 8 * r + 4 then 1 else 0
  | n102 = if n ≤ 8 * r + 4 then 1 else 0
  | n104 = 0
  | n106 = 8 * r + 5
  | n107 = if n ≤ 8 * r + 5 then 1 else 0
  | n108 = if n ≤ 8 * r + 5 then 1 else 0
  | n110 = 0
  | n112 = 8 * r + 6
  | n113 = if n ≤ 8 * r + 6 then 1 else 0
  | n114 = if n ≤ 8 * r + 6 then 1 else 0
  | n116 = 0
  | n118 = 8 * r + 7
  | n119 = if n ≤ 8 * r + 7 then 1 else 0
  | n120 = if n ≤ 8 * r + 7 then 1 else 0
  | n121 = o + 2 * (q * so) + 16 * r + 2
  | n122 = a + 2 * (q * sa) + 16 * r + 2
  | n123 = b + 2 * (q * sb) + 16 * r + 2
  | n124 = o + 2 * (q * so) + 16 * r + 4
  | n125 = o + 2 * (q * so) + 16 * r + 6
  | n126 = a + 2 * (q * sa) + 16 * r + 6
  | n127 = b + 2 * (q * sb) + 16 * r + 6
  | n128 = o + 2 * (q * so) + 16 * r + 8
  | n130 = o + 2 * (q * so) + 16 * r + 10
  | n131 = a + 2 * (q * sa) + 16 * r + 10
  | n132 = b + 2 * (q * sb) + 16 * r + 10
  | n133 = o + 2 * (q * so) + 16 * r + 12

end Sol.AddSym
