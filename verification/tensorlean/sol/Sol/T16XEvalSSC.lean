import Sol.T16XPathsSSC
import Sol.NodeEval
open PtxSem.Semantics PtxSem.Symbolic

/-! # The 16-bit three-input kernel's integer terms and their values, mixed strides (input 1 strided, input 2 strided, input 3 contiguous) -/

namespace Sol.T16XSSC
open IntEval

variable {cx tid q r Q a b e o n W T p44 sa sb se so ssa ssb : ℤ}

/-- Bounds and alignment for thread `256 cx + tid`, with window `r` of row `q`, and for each array's row. -/
def Facts (cx tid q r Q a b e o n W T sa sb se so ssa ssb : ℤ) : Prop :=
  ThreadOk cx tid q r n W T ∧ RowOk o 2 q Q so (16 * W) 16 ∧ RowOk a 2 q Q sa (16 * (W * ssa)) 1 ∧
    RowOk b 2 q Q sb (16 * (W * ssb)) 1 ∧ RowOk e 2 q Q se (16 * W) 16 ∧ StepOk r W ssa ∧ StepOk r W ssb

local notation "ENV" => Params.env (params a b e o n W T p44 sa sb se so ssa ssb) cx tid
local notation "FACTS" => Facts cx tid q r Q a b e o n W T sa sb se so ssa ssb

theorem eT (h : FACTS) : N.nT.eval ENV = some (256 * cx + tid) := (h.1.eval 36 rfl rfl rfl).1
theorem eR (h : FACTS) : N.nR.eval ENV = some r := (h.1.eval 36 rfl rfl rfl).2.1
theorem eQ (h : FACTS) : N.nQ.eval ENV = some q := (h.1.eval 36 rfl rfl rfl).2.2

node_values (h : FACTS) in ENV

end Sol.T16XSSC
