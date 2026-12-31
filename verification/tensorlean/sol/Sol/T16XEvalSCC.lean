import Sol.T16XPathsSCC
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16XSCC
open Sol.T16XSCC.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 2 q Q sb (16 * W) 16 ∧ RowOk e 2 q Q se (16 * W) 16 ∧ StepOk r W ssa

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssa) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssa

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
  | n50 = q * sb
  | n51 = 2 * (q * sb)
  | n52 = b + 2 * (q * sb)
  | n53 = 16 * r
  | n54 = b + 2 * (q * sb) + 16 * r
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
  | n77 = q * sa
  | n78 = 2 * (q * sa)
  | n79 = a + 2 * (q * sa)
  | n81 = ssa
  | n82 = 8 * (r * ssa)
  | n83 = 16 * (r * ssa)
  | n84 = a + 2 * (q * sa) + 16 * (r * ssa)
  | n85 = 2 * ssa
  | n86 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n87 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n88 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n89 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n90 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n91 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n92 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
  | n93 = b + 2 * (q * sb) + 16 * r + 4
  | n94 = b + 2 * (q * sb) + 16 * r + 8
  | n95 = b + 2 * (q * sb) + 16 * r + 12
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
  | n140 = 8 * (r * ssa) + ssa
  | n141 = 16 * (r * ssa) + 2 * ssa
  | n142 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n143 = b + 2 * (q * sb) + 16 * r + 2
  | n144 = e + 2 * (q * se) + 16 * r + 2
  | n145 = o + 2 * (q * so) + 16 * r + 4
  | n146 = 8 * (r * ssa) + 2 * ssa
  | n147 = 16 * (r * ssa) + 4 * ssa
  | n148 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n149 = o + 2 * (q * so) + 16 * r + 6
  | n150 = 8 * (r * ssa) + 3 * ssa
  | n151 = 16 * (r * ssa) + 6 * ssa
  | n152 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n153 = b + 2 * (q * sb) + 16 * r + 6
  | n154 = e + 2 * (q * se) + 16 * r + 6
  | n155 = o + 2 * (q * so) + 16 * r + 8
  | n156 = 8 * (r * ssa) + 4 * ssa
  | n157 = 16 * (r * ssa) + 8 * ssa
  | n158 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n160 = o + 2 * (q * so) + 16 * r + 10
  | n161 = 8 * (r * ssa) + 5 * ssa
  | n162 = 16 * (r * ssa) + 10 * ssa
  | n163 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n164 = b + 2 * (q * sb) + 16 * r + 10
  | n165 = e + 2 * (q * se) + 16 * r + 10
  | n166 = o + 2 * (q * so) + 16 * r + 12
  | n167 = 8 * (r * ssa) + 6 * ssa
  | n168 = 16 * (r * ssa) + 12 * ssa
  | n169 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa

end Sol.T16XSCC
