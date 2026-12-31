import Sol.F32Paths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the fp32 two-input kernel's integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the row's first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32
open N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Thread, output row and input rows; each row is 16-byte aligned. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * W) 16 ∧ RowOk b 4 q Q sb (16 * W) 16

local notation "ENV" => Params.env (params a b o n W T p36 sa sb so) cx tid
local notation "FACTS" => Facts cx tid q r Q a b o n W T sa sb so

theorem e4 (h : FACTS) : n4.eval ENV = some (256 * cx + tid) := (h.1.eval 28 rfl rfl rfl).1
theorem e14 (h : FACTS) : n14.eval ENV = some r := (h.1.eval 28 rfl rfl rfl).2.1
theorem e26 (h : FACTS) : n26.eval ENV = some q := (h.1.eval 28 rfl rfl rfl).2.2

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
  | n73 = if n ≤ 4 * r then 1 else 0
  | n74 = if n ≤ 4 * r then 1 else 0
  | n76 = 0
  | n77 = 4 * r + 1
  | n78 = if n ≤ 4 * r + 1 then 1 else 0
  | n79 = if n ≤ 4 * r + 1 then 1 else 0
  | n81 = 0
  | n82 = 4 * r + 2
  | n83 = if n ≤ 4 * r + 2 then 1 else 0
  | n84 = if n ≤ 4 * r + 2 then 1 else 0
  | n86 = 0
  | n88 = 4 * r + 3
  | n89 = if n ≤ 4 * r + 3 then 1 else 0
  | n90 = if n ≤ 4 * r + 3 then 1 else 0
  | n91 = o + 4 * (q * so) + 16 * r + 4
  | n92 = a + 4 * (q * sa) + 16 * r + 4
  | n93 = b + 4 * (q * sb) + 16 * r + 4
  | n94 = o + 4 * (q * so) + 16 * r + 8
  | n95 = o + 4 * (q * so) + 16 * r + 12
  | n96 = a + 4 * (q * sa) + 16 * r + 12
  | n97 = b + 4 * (q * sb) + 16 * r + 12

end Sol.F32
