import Sol.F32SPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32S
open Sol.F32S.N IntEval

variable {cx tid q r Q a o n W T p28 sa so ss : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so ss : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ss)) 1 ∧ StepOk r W ss

local notation "ENV" => Params.env (params a o n W T p28 sa so ss) cx tid
local notation "FACTS" => Facts cx tid q r Q a o n W T sa so ss

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 20 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 20 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 20 rfl rfl rfl).2.2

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
  | n61 = ss
  | n62 = 4 * (r * ss)
  | n63 = 16 * (r * ss)
  | n64 = a + 4 * (q * sa) + 16 * (r * ss)
  | n65 = 4 * ss
  | n66 = a + 4 * (q * sa) + 16 * (r * ss) + 4 * ss
  | n67 = a + 4 * (q * sa) + 16 * (r * ss) + 8 * ss
  | n68 = a + 4 * (q * sa) + 16 * (r * ss) + 12 * ss
  | n69 = if n ≤ 4 * r then 1 else 0
  | n70 = if n ≤ 4 * r then 1 else 0
  | n72 = 0
  | n73 = 4 * r + 1
  | n74 = if n ≤ 4 * r + 1 then 1 else 0
  | n75 = if n ≤ 4 * r + 1 then 1 else 0
  | n77 = 0
  | n78 = 4 * r + 2
  | n79 = if n ≤ 4 * r + 2 then 1 else 0
  | n80 = if n ≤ 4 * r + 2 then 1 else 0
  | n82 = 0
  | n84 = 4 * r + 3
  | n85 = if n ≤ 4 * r + 3 then 1 else 0
  | n86 = if n ≤ 4 * r + 3 then 1 else 0
  | n87 = o + 4 * (q * so) + 16 * r + 4
  | n88 = 4 * (r * ss) + ss
  | n89 = 16 * (r * ss) + 4 * ss
  | n90 = a + 4 * (q * sa) + 16 * (r * ss) + 4 * ss
  | n91 = o + 4 * (q * so) + 16 * r + 8
  | n92 = 4 * (r * ss) + 2 * ss
  | n93 = 16 * (r * ss) + 8 * ss
  | n94 = a + 4 * (q * sa) + 16 * (r * ss) + 8 * ss
  | n95 = o + 4 * (q * so) + 16 * r + 12
  | n96 = 4 * (r * ss) + 3 * ss
  | n97 = 16 * (r * ss) + 12 * ss
  | n98 = a + 4 * (q * sa) + 16 * (r * ss) + 12 * ss

end Sol.F32S
