import Sol.CmpSSPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the fp32 comparison kernel's integer terms, both inputs strided, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.CmpSS
open Sol.CmpSS.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so ssa ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so ssa ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 1 q Q so (4 * W) 4 ∧ RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 4 q Q sb (16 * (W * ssb)) 1 ∧ StepOk r W ssa ∧ StepOk r W ssb

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so ssa ssb) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so ssa ssb

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV
  | n6 = if T ≤ 256 * cx + tid then 1 else 0
  | n16 = 4 * r
  | n17 = 4 * r
  | n28 = q * so
  | n29 = o + q * so
  | n31 = 0
  | n33 = 0
  | n34 = o + q * so
  | n36 = o + q * so
  | n37 = 0
  | n38 = 4 * r
  | n39 = 0
  | n41 = 4 * r + 4
  | n43 = n
  | n44 = if n < 4 * r + 4 then 1 else 0
  | n45 = if n < 4 * r + 4 then 1 else 0
  | n46 = o + q * so + 4 * r
  | n48 = o + q * so + 4 * r + 3
  | n49 = o + q * so + 4 * r
  | n52 = q * sa
  | n53 = 4 * (q * sa)
  | n54 = a + 4 * (q * sa)
  | n56 = ssa
  | n57 = 4 * (r * ssa)
  | n58 = 16 * (r * ssa)
  | n59 = a + 4 * (q * sa) + 16 * (r * ssa)
  | n60 = 4 * ssa
  | n61 = a + 4 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n62 = a + 4 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n63 = a + 4 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n66 = q * sb
  | n67 = 4 * (q * sb)
  | n68 = b + 4 * (q * sb)
  | n70 = ssb
  | n71 = 4 * (r * ssb)
  | n72 = 16 * (r * ssb)
  | n73 = b + 4 * (q * sb) + 16 * (r * ssb)
  | n74 = 4 * ssb
  | n75 = b + 4 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n76 = b + 4 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n77 = b + 4 * (q * sb) + 16 * (r * ssb) + 12 * ssb
  | n78 = if n ≤ 4 * r then 1 else 0
  | n79 = if n ≤ 4 * r then 1 else 0
  | n81 = 0
  | n82 = 4 * r + 1
  | n83 = if n ≤ 4 * r + 1 then 1 else 0
  | n84 = if n ≤ 4 * r + 1 then 1 else 0
  | n86 = 0
  | n87 = 4 * r + 2
  | n88 = if n ≤ 4 * r + 2 then 1 else 0
  | n89 = if n ≤ 4 * r + 2 then 1 else 0
  | n91 = 0
  | n92 = 4 * r + 3
  | n93 = if n ≤ 4 * r + 3 then 1 else 0
  | n94 = if n ≤ 4 * r + 3 then 1 else 0
  | n95 = o + q * so + 4 * r + 1
  | n96 = 4 * (r * ssa) + ssa
  | n97 = 16 * (r * ssa) + 4 * ssa
  | n98 = a + 4 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n99 = 4 * (r * ssb) + ssb
  | n100 = 16 * (r * ssb) + 4 * ssb
  | n101 = b + 4 * (q * sb) + 16 * (r * ssb) + 4 * ssb
  | n102 = o + q * so + 4 * r + 2
  | n103 = 4 * (r * ssa) + 2 * ssa
  | n104 = 16 * (r * ssa) + 8 * ssa
  | n105 = a + 4 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n106 = 4 * (r * ssb) + 2 * ssb
  | n107 = 16 * (r * ssb) + 8 * ssb
  | n108 = b + 4 * (q * sb) + 16 * (r * ssb) + 8 * ssb
  | n109 = o + q * so + 4 * r + 3
  | n110 = 4 * (r * ssa) + 3 * ssa
  | n111 = 16 * (r * ssa) + 12 * ssa
  | n112 = a + 4 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n113 = 4 * (r * ssb) + 3 * ssb
  | n114 = 16 * (r * ssb) + 12 * ssb
  | n115 = b + 4 * (q * sb) + 16 * (r * ssb) + 12 * ssb

end Sol.CmpSS
