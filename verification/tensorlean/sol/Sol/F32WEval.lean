import Sol.F32WPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32W
open Sol.F32W.N IntEval

variable {cx tid q r Q c x y o n W T p44 sc sx sy so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q c x y o n W T sc sx sy so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk c 1 q Q sc (16 * W) 4 ∧
    RowOk x 4 q Q sx (16 * W) 16 ∧ RowOk y 4 q Q sy (16 * W) 16

local notation "ENV" => Params.env (params c x y o n W T p44 sc sx sy so) cx tid
local notation "FACTS" => Facts cx tid q r Q c x y o n W T sc sx sy so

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
  | n48 = q * sc
  | n49 = c + q * sc
  | n50 = c + q * sc + 4 * r
  | n52 = 0
  | n53 = 0
  | n56 = q * sx
  | n57 = 4 * (q * sx)
  | n58 = x + 4 * (q * sx)
  | n59 = 16 * r
  | n60 = x + 4 * (q * sx) + 16 * r
  | n62 = 0
  | n63 = 0
  | n66 = q * sy
  | n67 = 4 * (q * sy)
  | n68 = y + 4 * (q * sy)
  | n69 = y + 4 * (q * sy) + 16 * r
  | n70 = 0
  | n71 = 0
  | n72 = o + 4 * (q * so) + 16 * r
  | n73 = o + 4 * (q * so) + 16 * r + 12
  | n75 = o + 4 * (q * so) + 16 * r
  | n76 = o + 4 * (q * so) + 16 * r + 4
  | n77 = o + 4 * (q * so) + 16 * r + 8
  | n78 = o + 4 * (q * so) + 16 * r + 12
  | n79 = x + 4 * (q * sx) + 16 * r + 8
  | n80 = y + 4 * (q * sy) + 16 * r + 8
  | n81 = if n ≤ 4 * r then 1 else 0
  | n82 = if n ≤ 4 * r then 1 else 0
  | n84 = 0
  | n85 = 4 * r + 1
  | n86 = if n ≤ 4 * r + 1 then 1 else 0
  | n87 = if n ≤ 4 * r + 1 then 1 else 0
  | n89 = 0
  | n90 = 4 * r + 2
  | n91 = if n ≤ 4 * r + 2 then 1 else 0
  | n92 = if n ≤ 4 * r + 2 then 1 else 0
  | n94 = 0
  | n95 = 4 * r + 3
  | n96 = if n ≤ 4 * r + 3 then 1 else 0
  | n97 = if n ≤ 4 * r + 3 then 1 else 0
  | n98 = o + 4 * (q * so) + 16 * r + 4
  | n99 = c + q * sc + 4 * r + 1
  | n100 = x + 4 * (q * sx) + 16 * r + 4
  | n101 = y + 4 * (q * sy) + 16 * r + 4
  | n102 = o + 4 * (q * so) + 16 * r + 8
  | n103 = c + q * sc + 4 * r + 2
  | n104 = o + 4 * (q * so) + 16 * r + 12
  | n105 = c + q * sc + 4 * r + 3
  | n106 = x + 4 * (q * sx) + 16 * r + 12
  | n107 = y + 4 * (q * sy) + 16 * r + 12

end Sol.F32W
