import Sol.F32WPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. `node_values` finds and proves the value of
each recorded term: the rows' first bytes, the tests that choose the path, and the addresses.
-/

namespace Sol.F32W
open IntEval

variable {cx tid q r Q c x y o n W T p44 sc sx sy so : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q c x y o n W T sc sx sy so : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk c 1 q Q sc (16 * W) 4 ∧
    RowOk x 4 q Q sx (16 * W) 16 ∧ RowOk y 4 q Q sy (16 * W) 16

local notation "ENV" => Params.env (params c x y o n W T p44 sc sx sy so) cx tid
local notation "FACTS" => Facts cx tid q r Q c x y o n W T sc sx sy so

theorem eT (h : FACTS) : N.nT.eval ENV = some (256 * cx + tid) := (h.1.eval 36 rfl rfl rfl).1
theorem eR (h : FACTS) : N.nR.eval ENV = some r := (h.1.eval 36 rfl rfl rfl).2.1
theorem eQ (h : FACTS) : N.nQ.eval ENV = some q := (h.1.eval 36 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV

end Sol.F32W
