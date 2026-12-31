import Sol.T16Paths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the bf16 and fp16 three-input kernels' integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16
open Sol.T16.N IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * W) 16 ∧
    RowOk b 2 q Q sb (16 * W) 16 ∧ RowOk e 2 q Q se (16 * W) 16

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so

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
  | n50 = q * sa
  | n51 = 2 * (q * sa)
  | n52 = a + 2 * (q * sa)
  | n53 = 16 * r
  | n54 = a + 2 * (q * sa) + 16 * r
  | n56 = 0
  | n57 = 0
  | n60 = q * sb
  | n61 = 2 * (q * sb)
  | n62 = b + 2 * (q * sb)
  | n63 = b + 2 * (q * sb) + 16 * r
  | n64 = 0
  | n65 = 0
  | n68 = q * se
  | n69 = 2 * (q * se)
  | n70 = e + 2 * (q * se)
  | n71 = e + 2 * (q * se) + 16 * r
  | n72 = 0
  | n73 = 0
  | n74 = o + 2 * (q * so) + 16 * r
  | n75 = o + 2 * (q * so) + 16 * r + 14
  | n77 = o + 2 * (q * so) + 16 * r
  | n79 = o + 2 * (q * so) + 16 * r + 4
  | n80 = o + 2 * (q * so) + 16 * r + 8
  | n82 = o + 2 * (q * so) + 16 * r + 12
  | n83 = a + 2 * (q * sa) + 16 * r + 4
  | n84 = a + 2 * (q * sa) + 16 * r + 8
  | n85 = a + 2 * (q * sa) + 16 * r + 12
  | n86 = b + 2 * (q * sb) + 16 * r + 4
  | n87 = b + 2 * (q * sb) + 16 * r + 8
  | n88 = b + 2 * (q * sb) + 16 * r + 12
  | n89 = e + 2 * (q * se) + 16 * r + 4
  | n90 = e + 2 * (q * se) + 16 * r + 8
  | n91 = e + 2 * (q * se) + 16 * r + 12
  | n92 = if n ≤ 8 * r then 1 else 0
  | n93 = if n ≤ 8 * r then 1 else 0
  | n95 = 0
  | n96 = 8 * r + 1
  | n97 = if n ≤ 8 * r + 1 then 1 else 0
  | n98 = if n ≤ 8 * r + 1 then 1 else 0
  | n100 = 0
  | n101 = 8 * r + 2
  | n102 = if n ≤ 8 * r + 2 then 1 else 0
  | n103 = if n ≤ 8 * r + 2 then 1 else 0
  | n105 = 0
  | n106 = 8 * r + 3
  | n107 = if n ≤ 8 * r + 3 then 1 else 0
  | n108 = if n ≤ 8 * r + 3 then 1 else 0
  | n110 = 0
  | n111 = 8 * r + 4
  | n112 = if n ≤ 8 * r + 4 then 1 else 0
  | n113 = if n ≤ 8 * r + 4 then 1 else 0
  | n115 = 0
  | n117 = 8 * r + 5
  | n118 = if n ≤ 8 * r + 5 then 1 else 0
  | n119 = if n ≤ 8 * r + 5 then 1 else 0
  | n121 = 0
  | n123 = 8 * r + 6
  | n124 = if n ≤ 8 * r + 6 then 1 else 0
  | n125 = if n ≤ 8 * r + 6 then 1 else 0
  | n127 = 0
  | n129 = 8 * r + 7
  | n130 = if n ≤ 8 * r + 7 then 1 else 0
  | n131 = if n ≤ 8 * r + 7 then 1 else 0
  | n132 = o + 2 * (q * so) + 16 * r + 2
  | n133 = a + 2 * (q * sa) + 16 * r + 2
  | n134 = b + 2 * (q * sb) + 16 * r + 2
  | n135 = e + 2 * (q * se) + 16 * r + 2
  | n136 = o + 2 * (q * so) + 16 * r + 4
  | n137 = o + 2 * (q * so) + 16 * r + 6
  | n138 = a + 2 * (q * sa) + 16 * r + 6
  | n139 = b + 2 * (q * sb) + 16 * r + 6
  | n140 = e + 2 * (q * se) + 16 * r + 6
  | n141 = o + 2 * (q * so) + 16 * r + 8
  | n143 = o + 2 * (q * so) + 16 * r + 10
  | n144 = a + 2 * (q * sa) + 16 * r + 10
  | n145 = b + 2 * (q * sb) + 16 * r + 10
  | n146 = e + 2 * (q * se) + 16 * r + 10
  | n147 = o + 2 * (q * so) + 16 * r + 12

end Sol.T16
