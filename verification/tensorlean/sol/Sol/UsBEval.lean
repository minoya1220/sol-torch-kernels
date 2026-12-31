import Sol.UsBPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.UsB
open Sol.UsB.N IntEval

variable {cx tid q r Q a o n W T p28 sa so ss : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so ss : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ss)) 1 ∧ StepOk r W ss

local notation "ENV" => Params.env (params a o n W T p28 sa so ss) cx tid
local notation "FACTS" => Facts cx tid q r Q a o n W T sa so ss

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 20 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 20 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 20 rfl rfl rfl).2.2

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
  | n48 = 16 * r
  | n49 = o + 2 * (q * so) + 16 * r
  | n51 = o + 2 * (q * so) + 16 * r + 14
  | n53 = o + 2 * (q * so) + 16 * r
  | n55 = o + 2 * (q * so) + 16 * r + 4
  | n56 = o + 2 * (q * so) + 16 * r + 8
  | n58 = o + 2 * (q * so) + 16 * r + 12
  | n61 = q * sa
  | n62 = 2 * (q * sa)
  | n63 = a + 2 * (q * sa)
  | n65 = ss
  | n66 = 8 * (r * ss)
  | n67 = 16 * (r * ss)
  | n68 = a + 2 * (q * sa) + 16 * (r * ss)
  | n69 = 2 * ss
  | n70 = a + 2 * (q * sa) + 16 * (r * ss) + 2 * ss
  | n71 = a + 2 * (q * sa) + 16 * (r * ss) + 4 * ss
  | n72 = a + 2 * (q * sa) + 16 * (r * ss) + 6 * ss
  | n73 = a + 2 * (q * sa) + 16 * (r * ss) + 8 * ss
  | n74 = a + 2 * (q * sa) + 16 * (r * ss) + 10 * ss
  | n75 = a + 2 * (q * sa) + 16 * (r * ss) + 12 * ss
  | n76 = a + 2 * (q * sa) + 16 * (r * ss) + 14 * ss
  | n77 = if n ≤ 8 * r then 1 else 0
  | n78 = if n ≤ 8 * r then 1 else 0
  | n80 = 0
  | n81 = 8 * r + 1
  | n82 = if n ≤ 8 * r + 1 then 1 else 0
  | n83 = if n ≤ 8 * r + 1 then 1 else 0
  | n85 = 0
  | n86 = 8 * r + 2
  | n87 = if n ≤ 8 * r + 2 then 1 else 0
  | n88 = if n ≤ 8 * r + 2 then 1 else 0
  | n90 = 0
  | n91 = 8 * r + 3
  | n92 = if n ≤ 8 * r + 3 then 1 else 0
  | n93 = if n ≤ 8 * r + 3 then 1 else 0
  | n95 = 0
  | n96 = 8 * r + 4
  | n97 = if n ≤ 8 * r + 4 then 1 else 0
  | n98 = if n ≤ 8 * r + 4 then 1 else 0
  | n100 = 0
  | n102 = 8 * r + 5
  | n103 = if n ≤ 8 * r + 5 then 1 else 0
  | n104 = if n ≤ 8 * r + 5 then 1 else 0
  | n106 = 0
  | n108 = 8 * r + 6
  | n109 = if n ≤ 8 * r + 6 then 1 else 0
  | n110 = if n ≤ 8 * r + 6 then 1 else 0
  | n112 = 0
  | n114 = 8 * r + 7
  | n115 = if n ≤ 8 * r + 7 then 1 else 0
  | n116 = if n ≤ 8 * r + 7 then 1 else 0
  | n117 = o + 2 * (q * so) + 16 * r + 2
  | n118 = 8 * (r * ss) + ss
  | n119 = 16 * (r * ss) + 2 * ss
  | n120 = a + 2 * (q * sa) + 16 * (r * ss) + 2 * ss
  | n121 = o + 2 * (q * so) + 16 * r + 4
  | n122 = 8 * (r * ss) + 2 * ss
  | n123 = 16 * (r * ss) + 4 * ss
  | n124 = a + 2 * (q * sa) + 16 * (r * ss) + 4 * ss
  | n125 = o + 2 * (q * so) + 16 * r + 6
  | n126 = 8 * (r * ss) + 3 * ss
  | n127 = 16 * (r * ss) + 6 * ss
  | n128 = a + 2 * (q * sa) + 16 * (r * ss) + 6 * ss
  | n129 = o + 2 * (q * so) + 16 * r + 8
  | n130 = 8 * (r * ss) + 4 * ss
  | n131 = 16 * (r * ss) + 8 * ss
  | n132 = a + 2 * (q * sa) + 16 * (r * ss) + 8 * ss
  | n134 = o + 2 * (q * so) + 16 * r + 10
  | n135 = 8 * (r * ss) + 5 * ss
  | n136 = 16 * (r * ss) + 10 * ss
  | n137 = a + 2 * (q * sa) + 16 * (r * ss) + 10 * ss
  | n138 = o + 2 * (q * so) + 16 * r + 12
  | n139 = 8 * (r * ss) + 6 * ss
  | n140 = 16 * (r * ss) + 12 * ss
  | n141 = a + 2 * (q * sa) + 16 * (r * ss) + 12 * ss

end Sol.UsB
