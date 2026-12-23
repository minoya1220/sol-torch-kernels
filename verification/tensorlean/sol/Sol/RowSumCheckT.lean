import Sol.RowSumRun
import Sol.PathGridD

open PtxSem.Symbolic.Reconstruct.WarpBfly

namespace Sol.RowSum

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
/-- Kernel-decided: the run of the lanes with tid % 32 = 0 passes every check. -/
theorem check_true : check true = true := by decide +kernel

end Sol.RowSum
