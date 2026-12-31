import Sol.T16WPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.T16W
open Sol.T16W.N IntEval

variable {cx tid q r Q c x y o n W T p44 sc sx sy so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q c x y o n W T sc sx sy so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk c 1 q Q sc (16 * W) 8 ∧
    RowOk x 2 q Q sx (16 * W) 16 ∧ RowOk y 2 q Q sy (16 * W) 16

local notation "ENV" => Params.env (params c x y o n W T p44 sc sx sy so) cx tid
local notation "FACTS" => Facts cx tid q r Q c x y o n W T sc sx sy so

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
  | n50 = q * sc
  | n51 = c + q * sc
  | n52 = c + q * sc + 8 * r
  | n54 = 0
  | n55 = 0
  | n58 = q * sx
  | n59 = 2 * (q * sx)
  | n60 = x + 2 * (q * sx)
  | n61 = 16 * r
  | n62 = x + 2 * (q * sx) + 16 * r
  | n64 = 0
  | n65 = 0
  | n68 = q * sy
  | n69 = 2 * (q * sy)
  | n70 = y + 2 * (q * sy)
  | n71 = y + 2 * (q * sy) + 16 * r
  | n72 = 0
  | n73 = 0
  | n74 = o + 2 * (q * so) + 16 * r
  | n75 = o + 2 * (q * so) + 16 * r + 14
  | n77 = o + 2 * (q * so) + 16 * r
  | n79 = o + 2 * (q * so) + 16 * r + 4
  | n80 = o + 2 * (q * so) + 16 * r + 8
  | n82 = o + 2 * (q * so) + 16 * r + 12
  | n83 = c + q * sc + 8 * r + 4
  | n84 = x + 2 * (q * sx) + 16 * r + 4
  | n85 = x + 2 * (q * sx) + 16 * r + 8
  | n86 = x + 2 * (q * sx) + 16 * r + 12
  | n87 = y + 2 * (q * sy) + 16 * r + 4
  | n88 = y + 2 * (q * sy) + 16 * r + 8
  | n89 = y + 2 * (q * sy) + 16 * r + 12
  | n90 = if n ≤ 8 * r then 1 else 0
  | n91 = if n ≤ 8 * r then 1 else 0
  | n93 = 0
  | n94 = 8 * r + 1
  | n95 = if n ≤ 8 * r + 1 then 1 else 0
  | n96 = if n ≤ 8 * r + 1 then 1 else 0
  | n98 = 0
  | n99 = 8 * r + 2
  | n100 = if n ≤ 8 * r + 2 then 1 else 0
  | n101 = if n ≤ 8 * r + 2 then 1 else 0
  | n103 = 0
  | n104 = 8 * r + 3
  | n105 = if n ≤ 8 * r + 3 then 1 else 0
  | n106 = if n ≤ 8 * r + 3 then 1 else 0
  | n108 = 0
  | n109 = 8 * r + 4
  | n110 = if n ≤ 8 * r + 4 then 1 else 0
  | n111 = if n ≤ 8 * r + 4 then 1 else 0
  | n113 = 0
  | n115 = 8 * r + 5
  | n116 = if n ≤ 8 * r + 5 then 1 else 0
  | n117 = if n ≤ 8 * r + 5 then 1 else 0
  | n119 = 0
  | n121 = 8 * r + 6
  | n122 = if n ≤ 8 * r + 6 then 1 else 0
  | n123 = if n ≤ 8 * r + 6 then 1 else 0
  | n125 = 0
  | n126 = 8 * r + 7
  | n127 = if n ≤ 8 * r + 7 then 1 else 0
  | n128 = if n ≤ 8 * r + 7 then 1 else 0
  | n129 = o + 2 * (q * so) + 16 * r + 2
  | n130 = c + q * sc + 8 * r + 1
  | n131 = x + 2 * (q * sx) + 16 * r + 2
  | n132 = y + 2 * (q * sy) + 16 * r + 2
  | n133 = o + 2 * (q * so) + 16 * r + 4
  | n134 = c + q * sc + 8 * r + 2
  | n135 = o + 2 * (q * so) + 16 * r + 6
  | n136 = c + q * sc + 8 * r + 3
  | n137 = x + 2 * (q * sx) + 16 * r + 6
  | n138 = y + 2 * (q * sy) + 16 * r + 6
  | n139 = o + 2 * (q * so) + 16 * r + 8
  | n141 = o + 2 * (q * so) + 16 * r + 10
  | n142 = c + q * sc + 8 * r + 5
  | n143 = x + 2 * (q * sx) + 16 * r + 10
  | n144 = y + 2 * (q * sy) + 16 * r + 10
  | n145 = o + 2 * (q * so) + 16 * r + 12
  | n146 = c + q * sc + 8 * r + 6
  | n147 = o + 2 * (q * so) + 16 * r + 14
  | n148 = c + q * sc + 8 * r + 7
  | n149 = x + 2 * (q * sx) + 16 * r + 14
  | n150 = y + 2 * (q * sy) + 16 * r + 14

end Sol.T16W
