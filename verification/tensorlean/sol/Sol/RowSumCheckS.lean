import Sol.RowSumRun
import Sol.PathGridD

open PtxSem.Symbolic.Reconstruct.WarpBfly

namespace Sol.RowSum

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
/-- Kernel-decided: the shuffle stages are well formed and cover every shuffle; the body fits the warp proof. -/
theorem stages_ok : Sol.stagesWF stages = true ∧ Sol.partOK stages (shfls body) = true := by decide +kernel

theorem body_ok : contOK [body] = true ∧ collOK body = true := by decide +kernel

end Sol.RowSum
