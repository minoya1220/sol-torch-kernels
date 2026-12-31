import Sol.T16XPathsCSS
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16XCSS
open Sol.T16XCSS.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssb sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssb sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * (W * sse)) 1 ∧ StepOk r W ssb ∧ StepOk r W sse

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssb sse) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssb sse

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
  | n90 = q * se
  | n91 = 2 * (q * se)
  | n92 = e + 2 * (q * se)
  | n94 = sse
  | n95 = 8 * (r * sse)
  | n96 = 16 * (r * sse)
  | n97 = e + 2 * (q * se) + 16 * (r * sse)
  | n98 = 2 * sse
  | n99 = e + 2 * (q * se) + 16 * (r * sse) + 2 * sse
  | n100 = e + 2 * (q * se) + 16 * (r * sse) + 4 * sse
  | n101 = e + 2 * (q * se) + 16 * (r * sse) + 6 * sse
  | n102 = e + 2 * (q * se) + 16 * (r * sse) + 8 * sse
  | n103 = e + 2 * (q * se) + 16 * (r * sse) + 10 * sse
  | n104 = e + 2 * (q * se) + 16 * (r * sse) + 12 * sse
  | n105 = e + 2 * (q * se) + 16 * (r * sse) + 14 * sse
  | n106 = if n ≤ 8 * r then 1 else 0
  | n107 = if n ≤ 8 * r then 1 else 0
  | n109 = 0
  | n110 = 8 * r + 1
  | n111 = if n ≤ 8 * r + 1 then 1 else 0
  | n112 = if n ≤ 8 * r + 1 then 1 else 0
  | n114 = 0
  | n115 = 8 * r + 2
  | n116 = if n ≤ 8 * r + 2 then 1 else 0
  | n117 = if n ≤ 8 * r + 2 then 1 else 0
  | n119 = 0
  | n120 = 8 * r + 3
  | n121 = if n ≤ 8 * r + 3 then 1 else 0
  | n122 = if n ≤ 8 * r + 3 then 1 else 0
  | n124 = 0
  | n125 = 8 * r + 4
  | n126 = if n ≤ 8 * r + 4 then 1 else 0
  | n127 = if n ≤ 8 * r + 4 then 1 else 0
  | n129 = 0
  | n131 = 8 * r + 5
  | n132 = if n ≤ 8 * r + 5 then 1 else 0
  | n133 = if n ≤ 8 * r + 5 then 1 else 0
  | n135 = 0
  | n137 = 8 * r + 6
  | n138 = if n ≤ 8 * r + 6 then 1 else 0
  | n139 = if n ≤ 8 * r + 6 then 1 else 0
  | n141 = 0
  | n143 = 8 * r + 7
  | n144 = if n ≤ 8 * r + 7 then 1 else 0
  | n145 = if n ≤ 8 * r + 7 then 1 else 0
  | n146 = o + 2 * (q * so) + 16 * r + 2
  | n147 = a + 2 * (q * sa) + 16 * r + 2
  | n148 = 8 * (r * ssb) + ssb
  | n149 = 16 * (r * ssb) + 2 * ssb
  | n150 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n151 = 8 * (r * sse) + sse
  | n152 = 16 * (r * sse) + 2 * sse
  | n153 = e + 2 * (q * se) + 16 * (r * sse) + 2 * sse
  | n154 = o + 2 * (q * so) + 16 * r + 4
  | n155 = 8 * (r * ssb) + 2 * ssb
  | n156 = 16 * (r * ssb) + 4 * ssb
  | n157 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n158 = 8 * (r * sse) + 2 * sse
  | n159 = 16 * (r * sse) + 4 * sse
  | n160 = e + 2 * (q * se) + 16 * (r * sse) + 4 * sse
  | n161 = o + 2 * (q * so) + 16 * r + 6
  | n162 = a + 2 * (q * sa) + 16 * r + 6
  | n163 = 8 * (r * ssb) + 3 * ssb
  | n164 = 16 * (r * ssb) + 6 * ssb
  | n165 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n166 = 8 * (r * sse) + 3 * sse
  | n167 = 16 * (r * sse) + 6 * sse
  | n168 = e + 2 * (q * se) + 16 * (r * sse) + 6 * sse
  | n169 = o + 2 * (q * so) + 16 * r + 8
  | n170 = 8 * (r * ssb) + 4 * ssb
  | n171 = 16 * (r * ssb) + 8 * ssb
  | n172 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n173 = 8 * (r * sse) + 4 * sse
  | n174 = 16 * (r * sse) + 8 * sse
  | n175 = e + 2 * (q * se) + 16 * (r * sse) + 8 * sse
  | n177 = o + 2 * (q * so) + 16 * r + 10
  | n178 = a + 2 * (q * sa) + 16 * r + 10
  | n179 = 8 * (r * ssb) + 5 * ssb
  | n180 = 16 * (r * ssb) + 10 * ssb
  | n181 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n182 = 8 * (r * sse) + 5 * sse
  | n183 = 16 * (r * sse) + 10 * sse
  | n184 = e + 2 * (q * se) + 16 * (r * sse) + 10 * sse
  | n185 = o + 2 * (q * so) + 16 * r + 12
  | n186 = 8 * (r * ssb) + 6 * ssb
  | n187 = 16 * (r * ssb) + 12 * ssb
  | n188 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n189 = 8 * (r * sse) + 6 * sse
  | n190 = 16 * (r * sse) + 12 * sse
  | n191 = e + 2 * (q * se) + 16 * (r * sse) + 12 * sse

end Sol.T16XCSS
