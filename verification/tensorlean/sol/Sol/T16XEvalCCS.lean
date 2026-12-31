import Sol.T16XPathsCCS
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16XCCS
open Sol.T16XCCS.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * W) 16 ∧ RowOk e 2 q Q se (16 * (W * sse)) 1 ∧ StepOk r W sse

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so sse) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so sse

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
  | n83 = q * se
  | n84 = 2 * (q * se)
  | n85 = e + 2 * (q * se)
  | n87 = sse
  | n88 = 8 * (r * sse)
  | n89 = 16 * (r * sse)
  | n90 = e + 2 * (q * se) + 16 * (r * sse)
  | n91 = 2 * sse
  | n92 = e + 2 * (q * se) + 16 * (r * sse) + 2 * sse
  | n93 = e + 2 * (q * se) + 16 * (r * sse) + 4 * sse
  | n94 = e + 2 * (q * se) + 16 * (r * sse) + 6 * sse
  | n95 = e + 2 * (q * se) + 16 * (r * sse) + 8 * sse
  | n96 = e + 2 * (q * se) + 16 * (r * sse) + 10 * sse
  | n97 = e + 2 * (q * se) + 16 * (r * sse) + 12 * sse
  | n98 = e + 2 * (q * se) + 16 * (r * sse) + 14 * sse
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
  | n141 = b + 2 * (q * sb) + 16 * r + 2
  | n142 = 8 * (r * sse) + sse
  | n143 = 16 * (r * sse) + 2 * sse
  | n144 = e + 2 * (q * se) + 16 * (r * sse) + 2 * sse
  | n145 = o + 2 * (q * so) + 16 * r + 4
  | n146 = 8 * (r * sse) + 2 * sse
  | n147 = 16 * (r * sse) + 4 * sse
  | n148 = e + 2 * (q * se) + 16 * (r * sse) + 4 * sse
  | n149 = o + 2 * (q * so) + 16 * r + 6
  | n150 = a + 2 * (q * sa) + 16 * r + 6
  | n151 = b + 2 * (q * sb) + 16 * r + 6
  | n152 = 8 * (r * sse) + 3 * sse
  | n153 = 16 * (r * sse) + 6 * sse
  | n154 = e + 2 * (q * se) + 16 * (r * sse) + 6 * sse
  | n155 = o + 2 * (q * so) + 16 * r + 8
  | n156 = 8 * (r * sse) + 4 * sse
  | n157 = 16 * (r * sse) + 8 * sse
  | n158 = e + 2 * (q * se) + 16 * (r * sse) + 8 * sse
  | n160 = o + 2 * (q * so) + 16 * r + 10
  | n161 = a + 2 * (q * sa) + 16 * r + 10
  | n162 = b + 2 * (q * sb) + 16 * r + 10
  | n163 = 8 * (r * sse) + 5 * sse
  | n164 = 16 * (r * sse) + 10 * sse
  | n165 = e + 2 * (q * se) + 16 * (r * sse) + 10 * sse
  | n166 = o + 2 * (q * so) + 16 * r + 12
  | n167 = 8 * (r * sse) + 6 * sse
  | n168 = 16 * (r * sse) + 12 * sse
  | n169 = e + 2 * (q * se) + 16 * (r * sse) + 12 * sse

end Sol.T16XCCS
