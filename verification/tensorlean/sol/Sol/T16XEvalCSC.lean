import Sol.T16XPathsCSC
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16XCSC
open Sol.T16XCSC.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * W) 16 ∧ StepOk r W ssb

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssb) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssb

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 36 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 36 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 36 rfl rfl rfl).2.2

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
  | n60 = q * se
  | n61 = 2 * (q * se)
  | n62 = e + 2 * (q * se)
  | n63 = e + 2 * (q * se) + 16 * r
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
  | n80 = q * sb
  | n81 = 2 * (q * sb)
  | n82 = b + 2 * (q * sb)
  | n84 = ssb
  | n85 = 8 * (r * ssb)
  | n86 = 16 * (r * ssb)
  | n87 = b + 2 * (q * sb) + 16 * (r * ssb)
  | n88 = 2 * ssb
  | n89 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n90 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n91 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n92 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n93 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n94 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n95 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb
  | n96 = e + 2 * (q * se) + 16 * r + 4
  | n97 = e + 2 * (q * se) + 16 * r + 8
  | n98 = e + 2 * (q * se) + 16 * r + 12
  | n99 = if n ≤ 8 * r then 1 else 0
  | n100 = if n ≤ 8 * r then 1 else 0
  | n102 = 0
  | n103 = 8 * r + 1
  | n104 = if n ≤ 8 * r + 1 then 1 else 0
  | n105 = if n ≤ 8 * r + 1 then 1 else 0
  | n107 = 0
  | n108 = 8 * r + 2
  | n109 = if n ≤ 8 * r + 2 then 1 else 0
  | n110 = if n ≤ 8 * r + 2 then 1 else 0
  | n112 = 0
  | n113 = 8 * r + 3
  | n114 = if n ≤ 8 * r + 3 then 1 else 0
  | n115 = if n ≤ 8 * r + 3 then 1 else 0
  | n117 = 0
  | n118 = 8 * r + 4
  | n119 = if n ≤ 8 * r + 4 then 1 else 0
  | n120 = if n ≤ 8 * r + 4 then 1 else 0
  | n122 = 0
  | n124 = 8 * r + 5
  | n125 = if n ≤ 8 * r + 5 then 1 else 0
  | n126 = if n ≤ 8 * r + 5 then 1 else 0
  | n128 = 0
  | n130 = 8 * r + 6
  | n131 = if n ≤ 8 * r + 6 then 1 else 0
  | n132 = if n ≤ 8 * r + 6 then 1 else 0
  | n134 = 0
  | n136 = 8 * r + 7
  | n137 = if n ≤ 8 * r + 7 then 1 else 0
  | n138 = if n ≤ 8 * r + 7 then 1 else 0
  | n139 = o + 2 * (q * so) + 16 * r + 2
  | n140 = a + 2 * (q * sa) + 16 * r + 2
  | n141 = 8 * (r * ssb) + ssb
  | n142 = 16 * (r * ssb) + 2 * ssb
  | n143 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n144 = e + 2 * (q * se) + 16 * r + 2
  | n145 = o + 2 * (q * so) + 16 * r + 4
  | n146 = 8 * (r * ssb) + 2 * ssb
  | n147 = 16 * (r * ssb) + 4 * ssb
  | n148 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n149 = o + 2 * (q * so) + 16 * r + 6
  | n150 = a + 2 * (q * sa) + 16 * r + 6
  | n151 = 8 * (r * ssb) + 3 * ssb
  | n152 = 16 * (r * ssb) + 6 * ssb
  | n153 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n154 = e + 2 * (q * se) + 16 * r + 6
  | n155 = o + 2 * (q * so) + 16 * r + 8
  | n156 = 8 * (r * ssb) + 4 * ssb
  | n157 = 16 * (r * ssb) + 8 * ssb
  | n158 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n160 = o + 2 * (q * so) + 16 * r + 10
  | n161 = a + 2 * (q * sa) + 16 * r + 10
  | n162 = 8 * (r * ssb) + 5 * ssb
  | n163 = 16 * (r * ssb) + 10 * ssb
  | n164 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n165 = e + 2 * (q * se) + 16 * r + 10
  | n166 = o + 2 * (q * so) + 16 * r + 12
  | n167 = 8 * (r * ssb) + 6 * ssb
  | n168 = 16 * (r * ssb) + 12 * ssb
  | n169 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb

end Sol.T16XCSC
