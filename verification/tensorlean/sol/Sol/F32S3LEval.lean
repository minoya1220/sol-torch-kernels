import Sol.F32S3LPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32S3L
open Sol.F32S3.N IntEval

variable {cx tid q r Q a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b d o n W T sa sb sd so ssa ssb ssd : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 4 q Q sb (16 * (W * ssb)) 1 ∧ RowOk d 4 q Q sd (16 * (W * ssd)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb ∧
    StepOk r W ssd

local notation "ENV" => Params.env (params a b d o n W T p44 sa sb sd so ssa ssb ssd) cx tid
local notation "FACTS" => Facts cx tid q r Q a b d o n W T sa sb sd so ssa ssb ssd

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 36 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 36 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 36 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 4 * r
  | n17 = 4 * r
  | n28 = q * so
  | n30 = 4 * (q * so)
  | n31 = o + 4 * (q * so)
  | n32 = (o + 4 * (q * so)) / 4
  | n34 = 0
  | n35 = (o + 4 * (q * so)) / 4
  | n37 = (o + 4 * (q * so)) / 4
  | n38 = 0
  | n39 = 4 * r
  | n40 = 0
  | n41 = 4 * r + 4
  | n43 = n
  | n44 = if n < 4 * r + 4 then 1 else 0
  | n45 = if n < 4 * r + 4 then 1 else 0
  | n46 = 16 * r
  | n47 = o + 4 * (q * so) + 16 * r
  | n49 = o + 4 * (q * so) + 16 * r + 12
  | n51 = o + 4 * (q * so) + 16 * r
  | n52 = o + 4 * (q * so) + 16 * r + 4
  | n53 = o + 4 * (q * so) + 16 * r + 8
  | n54 = o + 4 * (q * so) + 16 * r + 12
  | n57 = q * sa
  | n58 = 4 * (q * sa)
  | n59 = a + 4 * (q * sa)
  | n61 = ssa
  | n62 = 4 * (r * ssa)
  | n63 = 16 * (r * ssa)
  | n64 = a + 4 * (q * sa) + 16 * (r * ssa)
  | n65 = 4 * ssa
  | n66 = a + 4 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n67 = a + 4 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n68 = a + 4 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n71 = q * sb
  | n72 = 4 * (q * sb)
  | n73 = b + 4 * (q * sb)
  | n75 = ssb
  | n76 = 4 * (r * ssb)
  | n77 = 16 * (r * ssb)
  | n78 = b + 4 * (q * sb) + 16 * (r * ssb)
  | n79 = 4 * ssb
  | n80 = b + 4 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n81 = b + 4 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n82 = b + 4 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n85 = q * sd
  | n86 = 4 * (q * sd)
  | n87 = d + 4 * (q * sd)
  | n89 = ssd
  | n90 = 4 * (r * ssd)
  | n91 = 16 * (r * ssd)
  | n92 = d + 4 * (q * sd) + 16 * (r * ssd)
  | n93 = 4 * ssd
  | n94 = d + 4 * (q * sd) + 16 * (r * ssd) + 4 * ssd
  | n95 = d + 4 * (q * sd) + 16 * (r * ssd) + 8 * ssd
  | n96 = d + 4 * (q * sd) + 16 * (r * ssd) + 12 * ssd
  | n97 = if n ≤ 4 * r then 1 else 0
  | n98 = if n ≤ 4 * r then 1 else 0
  | n100 = 0
  | n101 = 4 * r + 1
  | n102 = if n ≤ 4 * r + 1 then 1 else 0
  | n103 = if n ≤ 4 * r + 1 then 1 else 0
  | n105 = 0
  | n106 = 4 * r + 2
  | n107 = if n ≤ 4 * r + 2 then 1 else 0
  | n108 = if n ≤ 4 * r + 2 then 1 else 0
  | n110 = 0
  | n112 = 4 * r + 3
  | n113 = if n ≤ 4 * r + 3 then 1 else 0
  | n114 = if n ≤ 4 * r + 3 then 1 else 0
  | n115 = o + 4 * (q * so) + 16 * r + 4
  | n116 = 4 * (r * ssa) + ssa
  | n117 = 16 * (r * ssa) + 4 * ssa
  | n118 = a + 4 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n119 = 4 * (r * ssb) + ssb
  | n120 = 16 * (r * ssb) + 4 * ssb
  | n121 = b + 4 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n122 = 4 * (r * ssd) + ssd
  | n123 = 16 * (r * ssd) + 4 * ssd
  | n124 = d + 4 * (q * sd) + 16 * (r * ssd) + 4 * ssd
  | n125 = o + 4 * (q * so) + 16 * r + 8
  | n126 = 4 * (r * ssa) + 2 * ssa
  | n127 = 16 * (r * ssa) + 8 * ssa
  | n128 = a + 4 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n129 = 4 * (r * ssb) + 2 * ssb
  | n130 = 16 * (r * ssb) + 8 * ssb
  | n131 = b + 4 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n132 = 4 * (r * ssd) + 2 * ssd
  | n133 = 16 * (r * ssd) + 8 * ssd
  | n134 = d + 4 * (q * sd) + 16 * (r * ssd) + 8 * ssd
  | n135 = o + 4 * (q * so) + 16 * r + 12
  | n136 = 4 * (r * ssa) + 3 * ssa
  | n137 = 16 * (r * ssa) + 12 * ssa
  | n138 = a + 4 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n139 = 4 * (r * ssb) + 3 * ssb
  | n140 = 16 * (r * ssb) + 12 * ssb
  | n141 = b + 4 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n142 = 4 * (r * ssd) + 3 * ssd
  | n143 = 16 * (r * ssd) + 12 * ssd
  | n144 = d + 4 * (q * sd) + 16 * (r * ssd) + 12 * ssd

end Sol.F32S3L
