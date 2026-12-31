import Sol.UsBBPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.UsBB
open Sol.UsBB.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so ssa ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssa ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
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
  | n95 = if n ≤ 8 * r then 1 else 0
  | n96 = if n ≤ 8 * r then 1 else 0
  | n98 = 0
  | n99 = 8 * r + 1
  | n100 = if n ≤ 8 * r + 1 then 1 else 0
  | n101 = if n ≤ 8 * r + 1 then 1 else 0
  | n103 = 0
  | n104 = 8 * r + 2
  | n105 = if n ≤ 8 * r + 2 then 1 else 0
  | n106 = if n ≤ 8 * r + 2 then 1 else 0
  | n108 = 0
  | n109 = 8 * r + 3
  | n110 = if n ≤ 8 * r + 3 then 1 else 0
  | n111 = if n ≤ 8 * r + 3 then 1 else 0
  | n113 = 0
  | n114 = 8 * r + 4
  | n115 = if n ≤ 8 * r + 4 then 1 else 0
  | n116 = if n ≤ 8 * r + 4 then 1 else 0
  | n118 = 0
  | n120 = 8 * r + 5
  | n121 = if n ≤ 8 * r + 5 then 1 else 0
  | n122 = if n ≤ 8 * r + 5 then 1 else 0
  | n124 = 0
  | n126 = 8 * r + 6
  | n127 = if n ≤ 8 * r + 6 then 1 else 0
  | n128 = if n ≤ 8 * r + 6 then 1 else 0
  | n130 = 0
  | n132 = 8 * r + 7
  | n133 = if n ≤ 8 * r + 7 then 1 else 0
  | n134 = if n ≤ 8 * r + 7 then 1 else 0
  | n135 = o + 2 * (q * so) + 16 * r + 2
  | n136 = 8 * (r * ssa) + ssa
  | n137 = 16 * (r * ssa) + 2 * ssa
  | n138 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n139 = 8 * (r * ssb) + ssb
  | n140 = 16 * (r * ssb) + 2 * ssb
  | n141 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n142 = o + 2 * (q * so) + 16 * r + 4
  | n143 = 8 * (r * ssa) + 2 * ssa
  | n144 = 16 * (r * ssa) + 4 * ssa
  | n145 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n146 = 8 * (r * ssb) + 2 * ssb
  | n147 = 16 * (r * ssb) + 4 * ssb
  | n148 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n149 = o + 2 * (q * so) + 16 * r + 6
  | n150 = 8 * (r * ssa) + 3 * ssa
  | n151 = 16 * (r * ssa) + 6 * ssa
  | n152 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n153 = 8 * (r * ssb) + 3 * ssb
  | n154 = 16 * (r * ssb) + 6 * ssb
  | n155 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n156 = o + 2 * (q * so) + 16 * r + 8
  | n157 = 8 * (r * ssa) + 4 * ssa
  | n158 = 16 * (r * ssa) + 8 * ssa
  | n159 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n160 = 8 * (r * ssb) + 4 * ssb
  | n161 = 16 * (r * ssb) + 8 * ssb
  | n162 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n164 = o + 2 * (q * so) + 16 * r + 10
  | n165 = 8 * (r * ssa) + 5 * ssa
  | n166 = 16 * (r * ssa) + 10 * ssa
  | n167 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n168 = 8 * (r * ssb) + 5 * ssb
  | n169 = 16 * (r * ssb) + 10 * ssb
  | n170 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n171 = o + 2 * (q * so) + 16 * r + 12
  | n172 = 8 * (r * ssa) + 6 * ssa
  | n173 = 16 * (r * ssa) + 12 * ssa
  | n174 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n175 = 8 * (r * ssb) + 6 * ssb
  | n176 = 16 * (r * ssb) + 12 * ssb
  | n177 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb

end Sol.UsBB
