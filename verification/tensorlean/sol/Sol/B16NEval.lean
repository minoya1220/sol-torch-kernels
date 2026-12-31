import Sol.B16NPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.B16N
open Sol.B16N.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ StepOk r W ssb

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so ssb) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so ssb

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
  | n67 = a + 2 * (q * sa) + 16 * r + 4
  | n68 = a + 2 * (q * sa) + 16 * r + 8
  | n69 = a + 2 * (q * sa) + 16 * r + 12
  | n72 = q * sb
  | n73 = 2 * (q * sb)
  | n74 = b + 2 * (q * sb)
  | n76 = ssb
  | n77 = 8 * (r * ssb)
  | n78 = 16 * (r * ssb)
  | n79 = b + 2 * (q * sb) + 16 * (r * ssb)
  | n80 = 2 * ssb
  | n81 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n82 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n83 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n84 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n85 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n86 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n87 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb
  | n88 = if n ≤ 8 * r then 1 else 0
  | n89 = if n ≤ 8 * r then 1 else 0
  | n91 = 0
  | n92 = 8 * r + 1
  | n93 = if n ≤ 8 * r + 1 then 1 else 0
  | n94 = if n ≤ 8 * r + 1 then 1 else 0
  | n96 = 0
  | n97 = 8 * r + 2
  | n98 = if n ≤ 8 * r + 2 then 1 else 0
  | n99 = if n ≤ 8 * r + 2 then 1 else 0
  | n101 = 0
  | n102 = 8 * r + 3
  | n103 = if n ≤ 8 * r + 3 then 1 else 0
  | n104 = if n ≤ 8 * r + 3 then 1 else 0
  | n106 = 0
  | n107 = 8 * r + 4
  | n108 = if n ≤ 8 * r + 4 then 1 else 0
  | n109 = if n ≤ 8 * r + 4 then 1 else 0
  | n111 = 0
  | n113 = 8 * r + 5
  | n114 = if n ≤ 8 * r + 5 then 1 else 0
  | n115 = if n ≤ 8 * r + 5 then 1 else 0
  | n117 = 0
  | n119 = 8 * r + 6
  | n120 = if n ≤ 8 * r + 6 then 1 else 0
  | n121 = if n ≤ 8 * r + 6 then 1 else 0
  | n123 = 0
  | n125 = 8 * r + 7
  | n126 = if n ≤ 8 * r + 7 then 1 else 0
  | n127 = if n ≤ 8 * r + 7 then 1 else 0
  | n128 = o + 2 * (q * so) + 16 * r + 2
  | n129 = a + 2 * (q * sa) + 16 * r + 2
  | n130 = 8 * (r * ssb) + ssb
  | n131 = 16 * (r * ssb) + 2 * ssb
  | n132 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n133 = o + 2 * (q * so) + 16 * r + 4
  | n134 = 8 * (r * ssb) + 2 * ssb
  | n135 = 16 * (r * ssb) + 4 * ssb
  | n136 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n137 = o + 2 * (q * so) + 16 * r + 6
  | n138 = a + 2 * (q * sa) + 16 * r + 6
  | n139 = 8 * (r * ssb) + 3 * ssb
  | n140 = 16 * (r * ssb) + 6 * ssb
  | n141 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n142 = o + 2 * (q * so) + 16 * r + 8
  | n143 = 8 * (r * ssb) + 4 * ssb
  | n144 = 16 * (r * ssb) + 8 * ssb
  | n145 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n147 = o + 2 * (q * so) + 16 * r + 10
  | n148 = a + 2 * (q * sa) + 16 * r + 10
  | n149 = 8 * (r * ssb) + 5 * ssb
  | n150 = 16 * (r * ssb) + 10 * ssb
  | n151 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n152 = o + 2 * (q * so) + 16 * r + 12
  | n153 = 8 * (r * ssb) + 6 * ssb
  | n154 = 16 * (r * ssb) + 12 * ssb
  | n155 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb

end Sol.B16N
