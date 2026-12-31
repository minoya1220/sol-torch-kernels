import Sol.T16XPathsSSC
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16XSSC
open Sol.T16XSSC.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * W) 16 ∧ StepOk r W ssa ∧ StepOk r W ssb

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssa ssb) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssa ssb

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
  | n50 = q * se
  | n51 = 2 * (q * se)
  | n52 = e + 2 * (q * se)
  | n53 = 16 * r
  | n54 = e + 2 * (q * se) + 16 * r
  | n56 = 0
  | n57 = 0
  | n58 = o + 2 * (q * so) + 16 * r
  | n59 = o + 2 * (q * so) + 16 * r + 14
  | n61 = o + 2 * (q * so) + 16 * r
  | n63 = o + 2 * (q * so) + 16 * r + 4
  | n64 = o + 2 * (q * so) + 16 * r + 8
  | n66 = o + 2 * (q * so) + 16 * r + 12
  | n69 = q * sa
  | n70 = 2 * (q * sa)
  | n71 = a + 2 * (q * sa)
  | n73 = ssa
  | n74 = 8 * (r * ssa)
  | n75 = 16 * (r * ssa)
  | n76 = a + 2 * (q * sa) + 16 * (r * ssa)
  | n77 = 2 * ssa
  | n78 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n79 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n80 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n81 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n82 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n83 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n84 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
  | n87 = q * sb
  | n88 = 2 * (q * sb)
  | n89 = b + 2 * (q * sb)
  | n91 = ssb
  | n92 = 8 * (r * ssb)
  | n93 = 16 * (r * ssb)
  | n94 = b + 2 * (q * sb) + 16 * (r * ssb)
  | n95 = 2 * ssb
  | n96 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n97 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n98 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n99 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n100 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n101 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n102 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb
  | n103 = e + 2 * (q * se) + 16 * r + 4
  | n104 = e + 2 * (q * se) + 16 * r + 8
  | n105 = e + 2 * (q * se) + 16 * r + 12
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
  | n147 = 8 * (r * ssa) + ssa
  | n148 = 16 * (r * ssa) + 2 * ssa
  | n149 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n150 = 8 * (r * ssb) + ssb
  | n151 = 16 * (r * ssb) + 2 * ssb
  | n152 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n153 = e + 2 * (q * se) + 16 * r + 2
  | n154 = o + 2 * (q * so) + 16 * r + 4
  | n155 = 8 * (r * ssa) + 2 * ssa
  | n156 = 16 * (r * ssa) + 4 * ssa
  | n157 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n158 = 8 * (r * ssb) + 2 * ssb
  | n159 = 16 * (r * ssb) + 4 * ssb
  | n160 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n161 = o + 2 * (q * so) + 16 * r + 6
  | n162 = 8 * (r * ssa) + 3 * ssa
  | n163 = 16 * (r * ssa) + 6 * ssa
  | n164 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n165 = 8 * (r * ssb) + 3 * ssb
  | n166 = 16 * (r * ssb) + 6 * ssb
  | n167 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n168 = e + 2 * (q * se) + 16 * r + 6
  | n169 = o + 2 * (q * so) + 16 * r + 8
  | n170 = 8 * (r * ssa) + 4 * ssa
  | n171 = 16 * (r * ssa) + 8 * ssa
  | n172 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n173 = 8 * (r * ssb) + 4 * ssb
  | n174 = 16 * (r * ssb) + 8 * ssb
  | n175 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n177 = o + 2 * (q * so) + 16 * r + 10
  | n178 = 8 * (r * ssa) + 5 * ssa
  | n179 = 16 * (r * ssa) + 10 * ssa
  | n180 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n181 = 8 * (r * ssb) + 5 * ssb
  | n182 = 16 * (r * ssb) + 10 * ssb
  | n183 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n184 = e + 2 * (q * se) + 16 * r + 10
  | n185 = o + 2 * (q * so) + 16 * r + 12
  | n186 = 8 * (r * ssa) + 6 * ssa
  | n187 = 16 * (r * ssa) + 12 * ssa
  | n188 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n189 = 8 * (r * ssb) + 6 * ssb
  | n190 = 16 * (r * ssb) + 12 * ssb
  | n191 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb

end Sol.T16XSSC
