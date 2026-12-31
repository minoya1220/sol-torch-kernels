import Sol.T16SPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16S
open Sol.T16S.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa ssb sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa ssb sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * (W * sse)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb ∧
    StepOk r W sse

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssa ssb sse) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssa ssb sse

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
  | n65 = ssa
  | n66 = 8 * (r * ssa)
  | n67 = 16 * (r * ssa)
  | n68 = a + 2 * (q * sa) + 16 * (r * ssa)
  | n69 = 2 * ssa
  | n70 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n71 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n72 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n73 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n74 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n75 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n76 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
  | n79 = q * sb
  | n80 = 2 * (q * sb)
  | n81 = b + 2 * (q * sb)
  | n83 = ssb
  | n84 = 8 * (r * ssb)
  | n85 = 16 * (r * ssb)
  | n86 = b + 2 * (q * sb) + 16 * (r * ssb)
  | n87 = 2 * ssb
  | n88 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n89 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n90 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n91 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n92 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n93 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n94 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb
  | n97 = q * se
  | n98 = 2 * (q * se)
  | n99 = e + 2 * (q * se)
  | n101 = sse
  | n102 = 8 * (r * sse)
  | n103 = 16 * (r * sse)
  | n104 = e + 2 * (q * se) + 16 * (r * sse)
  | n105 = 2 * sse
  | n106 = e + 2 * (q * se) + 16 * (r * sse) + 2 * sse
  | n107 = e + 2 * (q * se) + 16 * (r * sse) + 4 * sse
  | n108 = e + 2 * (q * se) + 16 * (r * sse) + 6 * sse
  | n109 = e + 2 * (q * se) + 16 * (r * sse) + 8 * sse
  | n110 = e + 2 * (q * se) + 16 * (r * sse) + 10 * sse
  | n111 = e + 2 * (q * se) + 16 * (r * sse) + 12 * sse
  | n112 = e + 2 * (q * se) + 16 * (r * sse) + 14 * sse
  | n113 = if n ≤ 8 * r then 1 else 0
  | n114 = if n ≤ 8 * r then 1 else 0
  | n116 = 0
  | n117 = 8 * r + 1
  | n118 = if n ≤ 8 * r + 1 then 1 else 0
  | n119 = if n ≤ 8 * r + 1 then 1 else 0
  | n121 = 0
  | n122 = 8 * r + 2
  | n123 = if n ≤ 8 * r + 2 then 1 else 0
  | n124 = if n ≤ 8 * r + 2 then 1 else 0
  | n126 = 0
  | n127 = 8 * r + 3
  | n128 = if n ≤ 8 * r + 3 then 1 else 0
  | n129 = if n ≤ 8 * r + 3 then 1 else 0
  | n131 = 0
  | n132 = 8 * r + 4
  | n133 = if n ≤ 8 * r + 4 then 1 else 0
  | n134 = if n ≤ 8 * r + 4 then 1 else 0
  | n136 = 0
  | n138 = 8 * r + 5
  | n139 = if n ≤ 8 * r + 5 then 1 else 0
  | n140 = if n ≤ 8 * r + 5 then 1 else 0
  | n142 = 0
  | n144 = 8 * r + 6
  | n145 = if n ≤ 8 * r + 6 then 1 else 0
  | n146 = if n ≤ 8 * r + 6 then 1 else 0
  | n148 = 0
  | n150 = 8 * r + 7
  | n151 = if n ≤ 8 * r + 7 then 1 else 0
  | n152 = if n ≤ 8 * r + 7 then 1 else 0
  | n153 = o + 2 * (q * so) + 16 * r + 2
  | n154 = 8 * (r * ssa) + ssa
  | n155 = 16 * (r * ssa) + 2 * ssa
  | n156 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n157 = 8 * (r * ssb) + ssb
  | n158 = 16 * (r * ssb) + 2 * ssb
  | n159 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n160 = 8 * (r * sse) + sse
  | n161 = 16 * (r * sse) + 2 * sse
  | n162 = e + 2 * (q * se) + 16 * (r * sse) + 2 * sse
  | n163 = o + 2 * (q * so) + 16 * r + 4
  | n164 = 8 * (r * ssa) + 2 * ssa
  | n165 = 16 * (r * ssa) + 4 * ssa
  | n166 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n167 = 8 * (r * ssb) + 2 * ssb
  | n168 = 16 * (r * ssb) + 4 * ssb
  | n169 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n170 = 8 * (r * sse) + 2 * sse
  | n171 = 16 * (r * sse) + 4 * sse
  | n172 = e + 2 * (q * se) + 16 * (r * sse) + 4 * sse
  | n173 = o + 2 * (q * so) + 16 * r + 6
  | n174 = 8 * (r * ssa) + 3 * ssa
  | n175 = 16 * (r * ssa) + 6 * ssa
  | n176 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n177 = 8 * (r * ssb) + 3 * ssb
  | n178 = 16 * (r * ssb) + 6 * ssb
  | n179 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n180 = 8 * (r * sse) + 3 * sse
  | n181 = 16 * (r * sse) + 6 * sse
  | n182 = e + 2 * (q * se) + 16 * (r * sse) + 6 * sse
  | n183 = o + 2 * (q * so) + 16 * r + 8
  | n184 = 8 * (r * ssa) + 4 * ssa
  | n185 = 16 * (r * ssa) + 8 * ssa
  | n186 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n187 = 8 * (r * ssb) + 4 * ssb
  | n188 = 16 * (r * ssb) + 8 * ssb
  | n189 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n190 = 8 * (r * sse) + 4 * sse
  | n191 = 16 * (r * sse) + 8 * sse
  | n192 = e + 2 * (q * se) + 16 * (r * sse) + 8 * sse
  | n194 = o + 2 * (q * so) + 16 * r + 10
  | n195 = 8 * (r * ssa) + 5 * ssa
  | n196 = 16 * (r * ssa) + 10 * ssa
  | n197 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n198 = 8 * (r * ssb) + 5 * ssb
  | n199 = 16 * (r * ssb) + 10 * ssb
  | n200 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n201 = 8 * (r * sse) + 5 * sse
  | n202 = 16 * (r * sse) + 10 * sse
  | n203 = e + 2 * (q * se) + 16 * (r * sse) + 10 * sse
  | n204 = o + 2 * (q * so) + 16 * r + 12
  | n205 = 8 * (r * ssa) + 6 * ssa
  | n206 = 16 * (r * ssa) + 12 * ssa
  | n207 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n208 = 8 * (r * ssb) + 6 * ssb
  | n209 = 16 * (r * ssb) + 12 * ssb
  | n210 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n211 = 8 * (r * sse) + 6 * sse
  | n212 = 16 * (r * sse) + 12 * sse
  | n213 = e + 2 * (q * se) + 16 * (r * sse) + 12 * sse

end Sol.T16S
