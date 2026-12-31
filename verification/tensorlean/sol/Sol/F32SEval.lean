import Sol.F32SPaths
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-!
# Values of the integer terms, for symbolic shapes

`Facts` is what a thread with a window needs. `node_values` finds and proves the value of
each recorded term: the rows' first bytes, the tests that choose the path, and the addresses.
-/

namespace Sol.F32S
open IntEval

variable {cx tid q r Q a o n W T p28 sa so ss : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a o n W T sa so ss : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 4 q Q so (16 * W) 16 ∧ RowOk a 4 q Q sa (16 * (W * ss)) 1 ∧ StepOk r W ss

local notation "ENV" => Params.env (params a o n W T p28 sa so ss) cx tid
local notation "FACTS" => Facts cx tid q r Q a o n W T sa so ss

theorem eT (h : FACTS) : N.nT.eval ENV = some (256 * cx + tid) := (h.1.eval 20 rfl rfl rfl).1
theorem eR (h : FACTS) : N.nR.eval ENV = some r := (h.1.eval 20 rfl rfl rfl).2.1
theorem eQ (h : FACTS) : N.nQ.eval ENV = some q := (h.1.eval 20 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV

end Sol.F32S
