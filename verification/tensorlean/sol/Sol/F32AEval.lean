import Sol.F32APaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. Each line of the table gives one term's value: the rows' first
bytes, the tests that choose the path, and every address that the thread reads or writes.
-/

namespace Sol.F32A
open Sol.F32A.N IntEval

variable {cx tid q r Q a b o n W T p36 sa sb so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b o n W T sa sb so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * W) 16 ∧
    RowOk b 4 q Q sb (16 * W) 1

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
  | n56 = o + 4 * (q * so) + 16 * r
  | n57 = o + 4 * (q * so) + 16 * r + 12
  | n59 = o + 4 * (q * so) + 16 * r
  | n60 = o + 4 * (q * so) + 16 * r + 4
  | n61 = o + 4 * (q * so) + 16 * r + 8
  | n62 = o + 4 * (q * so) + 16 * r + 12
  | n65 = q * sb
  | n66 = 4 * (q * sb)
  | n67 = b + 4 * (q * sb)
  | n68 = a + 4 * (q * sa) + 16 * r + 8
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
  | n88 = a + 4 * (q * sa) + 16 * r + 4
  | n89 = o + 4 * (q * so) + 16 * r + 8
  | n90 = o + 4 * (q * so) + 16 * r + 12
  | n91 = a + 4 * (q * sa) + 16 * r + 12

end Sol.F32A
