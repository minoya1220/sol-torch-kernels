import Sol.F32XPathsSCS
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32XSCS
open Sol.F32XSCS.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 4 q Q sb (16 * W) 16 ∧ RowOk e 4 q Q se (16 * (W * sse)) 1 ∧ StepOk r W ssa ∧ StepOk r W sse

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssa sse) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssa sse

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
  | n48 = q * sb
  | n49 = 4 * (q * sb)
  | n50 = b + 4 * (q * sb)
  | n51 = 16 * r
  | n52 = b + 4 * (q * sb) + 16 * r
  | n54 = 0
  | n55 = 0
  | n56 = o + 4 * (q * so) + 16 * r
  | n57 = o + 4 * (q * so) + 16 * r + 12
  | n59 = o + 4 * (q * so) + 16 * r
  | n60 = o + 4 * (q * so) + 16 * r + 4
  | n61 = o + 4 * (q * so) + 16 * r + 8
  | n62 = o + 4 * (q * so) + 16 * r + 12
  | n65 = q * sa
  | n66 = 4 * (q * sa)
  | n67 = a + 4 * (q * sa)
  | n69 = ssa
  | n70 = 4 * (r * ssa)
  | n71 = 16 * (r * ssa)
  | n72 = a + 4 * (q * sa) + 16 * (r * ssa)
  | n73 = 4 * ssa
  | n74 = a + 4 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n75 = a + 4 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n76 = a + 4 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n77 = b + 4 * (q * sb) + 16 * r + 8
  | n80 = q * se
  | n81 = 4 * (q * se)
  | n82 = e + 4 * (q * se)
  | n84 = sse
  | n85 = 4 * (r * sse)
  | n86 = 16 * (r * sse)
  | n87 = e + 4 * (q * se) + 16 * (r * sse)
  | n88 = 4 * sse
  | n89 = e + 4 * (q * se) + 16 * (r * sse) + 4 * sse
  | n90 = e + 4 * (q * se) + 16 * (r * sse) + 8 * sse
  | n91 = e + 4 * (q * se) + 16 * (r * sse) + 12 * sse
  | n92 = if n ≤ 4 * r then 1 else 0
  | n93 = if n ≤ 4 * r then 1 else 0
  | n95 = 0
  | n96 = 4 * r + 1
  | n97 = if n ≤ 4 * r + 1 then 1 else 0
  | n98 = if n ≤ 4 * r + 1 then 1 else 0
  | n100 = 0
  | n101 = 4 * r + 2
  | n102 = if n ≤ 4 * r + 2 then 1 else 0
  | n103 = if n ≤ 4 * r + 2 then 1 else 0
  | n105 = 0
  | n107 = 4 * r + 3
  | n108 = if n ≤ 4 * r + 3 then 1 else 0
  | n109 = if n ≤ 4 * r + 3 then 1 else 0
  | n110 = o + 4 * (q * so) + 16 * r + 4
  | n111 = 4 * (r * ssa) + ssa
  | n112 = 16 * (r * ssa) + 4 * ssa
  | n113 = a + 4 * (q * sa) + 16 * (r * ssa) + 4 * ssa
  | n114 = b + 4 * (q * sb) + 16 * r + 4
  | n115 = 4 * (r * sse) + sse
  | n116 = 16 * (r * sse) + 4 * sse
  | n117 = e + 4 * (q * se) + 16 * (r * sse) + 4 * sse
  | n118 = o + 4 * (q * so) + 16 * r + 8
  | n119 = 4 * (r * ssa) + 2 * ssa
  | n120 = 16 * (r * ssa) + 8 * ssa
  | n121 = a + 4 * (q * sa) + 16 * (r * ssa) + 8 * ssa
  | n122 = 4 * (r * sse) + 2 * sse
  | n123 = 16 * (r * sse) + 8 * sse
  | n124 = e + 4 * (q * se) + 16 * (r * sse) + 8 * sse
  | n125 = o + 4 * (q * so) + 16 * r + 12
  | n126 = 4 * (r * ssa) + 3 * ssa
  | n127 = 16 * (r * ssa) + 12 * ssa
  | n128 = a + 4 * (q * sa) + 16 * (r * ssa) + 12 * ssa
  | n129 = b + 4 * (q * sb) + 16 * r + 12
  | n130 = 4 * (r * sse) + 3 * sse
  | n131 = 16 * (r * sse) + 12 * sse
  | n132 = e + 4 * (q * se) + 16 * (r * sse) + 12 * sse

end Sol.F32XSCS
