import Sol.Cmp16NxPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the 16-bit comparison kernels' integer terms, first input strided and second contiguous, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.Cmp16Nx
open Sol.Cmp16Nx.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so ssa : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssa : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (8 * W) 8 ∧ RowOk b 2 q Q sb (16 * W) 16 ∧
    RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧ StepOk r W ssa

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so ssa) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so ssa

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
  | n47 = q * sb
  | n49 = 2 * (q * sb)
  | n50 = b + 2 * (q * sb)
  | n51 = 16 * r
  | n52 = b + 2 * (q * sb) + 16 * r
  | n54 = 0
  | n55 = 0
  | n56 = o + q * so + 8 * r
  | n58 = o + q * so + 8 * r + 7
  | n59 = o + q * so + 8 * r
  | n61 = o + q * so + 8 * r + 4
  | n64 = q * sa
  | n65 = 2 * (q * sa)
  | n66 = a + 2 * (q * sa)
  | n68 = ssa
  | n69 = 8 * (r * ssa)
  | n70 = 16 * (r * ssa)
  | n71 = a + 2 * (q * sa) + 16 * (r * ssa)
  | n72 = 2 * ssa
  | n73 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n74 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n75 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n76 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n77 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n78 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n79 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
  | n80 = b + 2 * (q * sb) + 16 * r + 4
  | n81 = b + 2 * (q * sb) + 16 * r + 8
  | n83 = b + 2 * (q * sb) + 16 * r + 12
  | n84 = if n ≤ 8 * r then 1 else 0
  | n85 = if n ≤ 8 * r then 1 else 0
  | n87 = 0
  | n88 = 8 * r + 1
  | n89 = if n ≤ 8 * r + 1 then 1 else 0
  | n90 = if n ≤ 8 * r + 1 then 1 else 0
  | n92 = 0
  | n93 = 8 * r + 2
  | n94 = if n ≤ 8 * r + 2 then 1 else 0
  | n95 = if n ≤ 8 * r + 2 then 1 else 0
  | n97 = 0
  | n98 = 8 * r + 3
  | n99 = if n ≤ 8 * r + 3 then 1 else 0
  | n100 = if n ≤ 8 * r + 3 then 1 else 0
  | n102 = 0
  | n103 = 8 * r + 4
  | n104 = if n ≤ 8 * r + 4 then 1 else 0
  | n105 = if n ≤ 8 * r + 4 then 1 else 0
  | n107 = 0
  | n109 = 8 * r + 5
  | n110 = if n ≤ 8 * r + 5 then 1 else 0
  | n111 = if n ≤ 8 * r + 5 then 1 else 0
  | n113 = 0
  | n115 = 8 * r + 6
  | n116 = if n ≤ 8 * r + 6 then 1 else 0
  | n117 = if n ≤ 8 * r + 6 then 1 else 0
  | n119 = 0
  | n120 = 8 * r + 7
  | n121 = if n ≤ 8 * r + 7 then 1 else 0
  | n122 = if n ≤ 8 * r + 7 then 1 else 0
  | n123 = o + q * so + 8 * r + 1
  | n124 = 8 * (r * ssa) + ssa
  | n125 = 16 * (r * ssa) + 2 * ssa
  | n126 = a + 2 * (q * sa) + 16 * (r * ssa) + 2 * ssa
  | n127 = b + 2 * (q * sb) + 16 * r + 2
  | n128 = o + q * so + 8 * r + 2
  | n129 = 8 * (r * ssa) + 2 * ssa
  | n130 = 16 * (r * ssa) + 4 * ssa
  | n131 = a + 2 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n132 = o + q * so + 8 * r + 3
  | n133 = 8 * (r * ssa) + 3 * ssa
  | n134 = 16 * (r * ssa) + 6 * ssa
  | n135 = a + 2 * (q * sa) + 16 * (r * ssa) + 6 * ssa
  | n136 = b + 2 * (q * sb) + 16 * r + 6
  | n137 = o + q * so + 8 * r + 4
  | n138 = 8 * (r * ssa) + 4 * ssa
  | n139 = 16 * (r * ssa) + 8 * ssa
  | n140 = a + 2 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n141 = o + q * so + 8 * r + 5
  | n142 = 8 * (r * ssa) + 5 * ssa
  | n143 = 16 * (r * ssa) + 10 * ssa
  | n144 = a + 2 * (q * sa) + 16 * (r * ssa) + 10 * ssa
  | n146 = b + 2 * (q * sb) + 16 * r + 10
  | n147 = o + q * so + 8 * r + 6
  | n148 = 8 * (r * ssa) + 6 * ssa
  | n149 = 16 * (r * ssa) + 12 * ssa
  | n150 = a + 2 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n151 = o + q * so + 8 * r + 7
  | n152 = 8 * (r * ssa) + 7 * ssa
  | n153 = 16 * (r * ssa) + 14 * ssa
  | n154 = a + 2 * (q * sa) + 16 * (r * ssa) + 14 * ssa
  | n155 = b + 2 * (q * sb) + 16 * r + 14

end Sol.Cmp16Nx
