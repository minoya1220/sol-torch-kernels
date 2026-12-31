import Sol.Cmp16SSPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the 16-bit comparison kernels' integer terms, both inputs strided, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.Cmp16SS
open Sol.Cmp16SS.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so ssa ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssa ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (8 * W) 8 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so ssa ssb) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so ssa ssb

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 8 * r
  | n17 = 8 * r
  | n28 = q * so
  | n29 = o + q * so
  | n31 = 0
  | n33 = 0
  | n34 = o + q * so
  | n36 = o + q * so
  | n37 = 0
  | n38 = 8 * r
  | n39 = 0
  | n40 = 8 * r + 8
  | n42 = n
  | n43 = if n < 8 * r + 8 then 1 else 0
  | n44 = if n < 8 * r + 8 then 1 else 0
  | n45 = o + q * so + 8 * r
  | n47 = o + q * so + 8 * r + 7
  | n48 = o + q * so + 8 * r
  | n50 = o + q * so + 8 * r + 4
  | n53 = q * sa
  | n55 = 2 * (q * sa)
  | n56 = a + 2 * (q * sa)
  | n58 = ssa
  | n59 = 8 * (r * ssa)
  | n60 = 16 * (r * ssa)
  | n61 = a + 2 * (q * sa) + 16 * (r * ssa)
  | n62 = 2 * ssa
  | n63 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n64 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n65 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n66 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n67 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n68 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n69 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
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
  | n124 = 8 * r + 7
  | n125 = if n ≤ 8 * r + 7 then 1 else 0
  | n126 = if n ≤ 8 * r + 7 then 1 else 0
  | n127 = o + q * so + 8 * r + 1
  | n128 = 8 * (r * ssa) + ssa
  | n129 = 16 * (r * ssa) + 2 * ssa
  | n130 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n131 = 8 * (r * ssb) + ssb
  | n132 = 16 * (r * ssb) + 2 * ssb
  | n133 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n134 = o + q * so + 8 * r + 2
  | n135 = 8 * (r * ssa) + 2 * ssa
  | n136 = 16 * (r * ssa) + 4 * ssa
  | n137 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n138 = 8 * (r * ssb) + 2 * ssb
  | n139 = 16 * (r * ssb) + 4 * ssb
  | n140 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n141 = o + q * so + 8 * r + 3
  | n142 = 8 * (r * ssa) + 3 * ssa
  | n143 = 16 * (r * ssa) + 6 * ssa
  | n144 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n145 = 8 * (r * ssb) + 3 * ssb
  | n146 = 16 * (r * ssb) + 6 * ssb
  | n147 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n148 = o + q * so + 8 * r + 4
  | n149 = 8 * (r * ssa) + 4 * ssa
  | n150 = 16 * (r * ssa) + 8 * ssa
  | n151 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n152 = 8 * (r * ssb) + 4 * ssb
  | n153 = 16 * (r * ssb) + 8 * ssb
  | n154 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n155 = o + q * so + 8 * r + 5
  | n156 = 8 * (r * ssa) + 5 * ssa
  | n157 = 16 * (r * ssa) + 10 * ssa
  | n158 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n159 = 8 * (r * ssb) + 5 * ssb
  | n160 = 16 * (r * ssb) + 10 * ssb
  | n161 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n162 = o + q * so + 8 * r + 6
  | n163 = 8 * (r * ssa) + 6 * ssa
  | n164 = 16 * (r * ssa) + 12 * ssa
  | n165 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n166 = 8 * (r * ssb) + 6 * ssb
  | n167 = 16 * (r * ssb) + 12 * ssb
  | n168 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n169 = o + q * so + 8 * r + 7
  | n170 = 8 * (r * ssa) + 7 * ssa
  | n171 = 16 * (r * ssa) + 14 * ssa
  | n172 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
  | n173 = 8 * (r * ssb) + 7 * ssb
  | n174 = 16 * (r * ssb) + 14 * ssb
  | n175 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb

end Sol.Cmp16SS
