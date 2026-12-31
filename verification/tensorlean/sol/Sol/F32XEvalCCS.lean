import Sol.F32XPathsCCS
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32XCCS
open Sol.F32XCCS.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so sse : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so sse : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * W) 16 ∧
    RowOk b 4 q Q sb (16 * W) 16 ∧ RowOk e 4 q Q se (16 * (W * sse)) 1 ∧ StepOk r W sse

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so sse) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so sse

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
  | n48 = q * sa
  | n49 = 4 * (q * sa)
  | n50 = a + 4 * (q * sa)
  | n51 = 16 * r
  | n52 = a + 4 * (q * sa) + 16 * r
  | n54 = 0
  | n55 = 0
  | n58 = q * sb
  | n59 = 4 * (q * sb)
  | n60 = b + 4 * (q * sb)
  | n61 = b + 4 * (q * sb) + 16 * r
  | n62 = 0
  | n63 = 0
  | n64 = o + 4 * (q * so) + 16 * r
  | n65 = o + 4 * (q * so) + 16 * r + 12
  | n67 = o + 4 * (q * so) + 16 * r
  | n68 = o + 4 * (q * so) + 16 * r + 4
  | n69 = o + 4 * (q * so) + 16 * r + 8
  | n70 = o + 4 * (q * so) + 16 * r + 12
  | n71 = a + 4 * (q * sa) + 16 * r + 8
  | n72 = b + 4 * (q * sb) + 16 * r + 8
  | n75 = q * se
  | n76 = 4 * (q * se)
  | n77 = e + 4 * (q * se)
  | n79 = sse
  | n80 = 4 * (r * sse)
  | n81 = 16 * (r * sse)
  | n82 = e + 4 * (q * se) + 16 * (r * sse)
  | n83 = 4 * sse
  | n84 = e + 4 * (q * se) + 16 * (r * sse) + 4 * sse
  | n85 = e + 4 * (q * se) + 16 * (r * sse) + 8 * sse
  | n86 = e + 4 * (q * se) + 16 * (r * sse) + 12 * sse
  | n87 = if n ≤ 4 * r then 1 else 0
  | n88 = if n ≤ 4 * r then 1 else 0
  | n90 = 0
  | n91 = 4 * r + 1
  | n92 = if n ≤ 4 * r + 1 then 1 else 0
  | n93 = if n ≤ 4 * r + 1 then 1 else 0
  | n95 = 0
  | n96 = 4 * r + 2
  | n97 = if n ≤ 4 * r + 2 then 1 else 0
  | n98 = if n ≤ 4 * r + 2 then 1 else 0
  | n100 = 0
  | n102 = 4 * r + 3
  | n103 = if n ≤ 4 * r + 3 then 1 else 0
  | n104 = if n ≤ 4 * r + 3 then 1 else 0
  | n105 = o + 4 * (q * so) + 16 * r + 4
  | n106 = a + 4 * (q * sa) + 16 * r + 4
  | n107 = b + 4 * (q * sb) + 16 * r + 4
  | n108 = 4 * (r * sse) + sse
  | n109 = 16 * (r * sse) + 4 * sse
  | n110 = e + 4 * (q * se) + 16 * (r * sse) + 4 * sse
  | n111 = o + 4 * (q * so) + 16 * r + 8
  | n112 = 4 * (r * sse) + 2 * sse
  | n113 = 16 * (r * sse) + 8 * sse
  | n114 = e + 4 * (q * se) + 16 * (r * sse) + 8 * sse
  | n115 = o + 4 * (q * so) + 16 * r + 12
  | n116 = a + 4 * (q * sa) + 16 * r + 12
  | n117 = b + 4 * (q * sb) + 16 * r + 12
  | n118 = 4 * (r * sse) + 3 * sse
  | n119 = 16 * (r * sse) + 12 * sse
  | n120 = e + 4 * (q * se) + 16 * (r * sse) + 12 * sse

end Sol.F32XCCS
