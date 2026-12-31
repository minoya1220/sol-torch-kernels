import Sol.Cmp16MxPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the 16-bit comparison kernels' integer terms, first input contiguous and second strided, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.Cmp16Mx
open Sol.Cmp16Mx.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (8 * W) 8 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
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
  | n47 = q * sa
  | n49 = 2 * (q * sa)
  | n50 = a + 2 * (q * sa)
  | n51 = 16 * r
  | n52 = a + 2 * (q * sa) + 16 * r
  | n54 = 0
  | n55 = 0
  | n56 = o + q * so + 8 * r
  | n58 = o + q * so + 8 * r + 7
  | n59 = o + q * so + 8 * r
  | n61 = o + q * so + 8 * r + 4
  | n62 = a + 2 * (q * sa) + 16 * r + 4
  | n63 = a + 2 * (q * sa) + 16 * r + 8
  | n65 = a + 2 * (q * sa) + 16 * r + 12
  | n68 = q * sb
  | n69 = 2 * (q * sb)
  | n70 = b + 2 * (q * sb)
  | n72 = ssb
  | n73 = 8 * (r * ssb)
  | n74 = 16 * (r * ssb)
  | n75 = b + 2 * (q * sb) + 16 * (r * ssb)
  | n76 = 2 * ssb
  | n77 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n78 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n79 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n80 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n81 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n82 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n83 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb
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
  | n124 = a + 2 * (q * sa) + 16 * r + 2
  | n125 = 8 * (r * ssb) + ssb
  | n126 = 16 * (r * ssb) + 2 * ssb
  | n127 = b + 2 * (q * sb) + 16 * (r * ssb) + 2 * ssb
  | n128 = o + q * so + 8 * r + 2
  | n129 = 8 * (r * ssb) + 2 * ssb
  | n130 = 16 * (r * ssb) + 4 * ssb
  | n131 = b + 2 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n132 = o + q * so + 8 * r + 3
  | n133 = a + 2 * (q * sa) + 16 * r + 6
  | n134 = 8 * (r * ssb) + 3 * ssb
  | n135 = 16 * (r * ssb) + 6 * ssb
  | n136 = b + 2 * (q * sb) + 16 * (r * ssb) + 6 * ssb
  | n137 = o + q * so + 8 * r + 4
  | n138 = 8 * (r * ssb) + 4 * ssb
  | n139 = 16 * (r * ssb) + 8 * ssb
  | n140 = b + 2 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n141 = o + q * so + 8 * r + 5
  | n143 = a + 2 * (q * sa) + 16 * r + 10
  | n144 = 8 * (r * ssb) + 5 * ssb
  | n145 = 16 * (r * ssb) + 10 * ssb
  | n146 = b + 2 * (q * sb) + 16 * (r * ssb) + 10 * ssb
  | n147 = o + q * so + 8 * r + 6
  | n148 = 8 * (r * ssb) + 6 * ssb
  | n149 = 16 * (r * ssb) + 12 * ssb
  | n150 = b + 2 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n151 = o + q * so + 8 * r + 7
  | n152 = a + 2 * (q * sa) + 16 * r + 14
  | n153 = 8 * (r * ssb) + 7 * ssb
  | n154 = 16 * (r * ssb) + 14 * ssb
  | n155 = b + 2 * (q * sb) + 16 * (r * ssb) + 14 * ssb

end Sol.Cmp16Mx
