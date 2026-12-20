import Sol.RowSum2Theorem

namespace Sol.RowSum2

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
/-- Kernel-decided: the run of lane class 2 passes every check. -/
theorem check_2 : check 2 = true := by decide +kernel

end Sol.RowSum2
