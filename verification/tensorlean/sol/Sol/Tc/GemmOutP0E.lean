import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 0 to 15. -/
theorem outPartE_0 : outPartE 0 = true := by decide +kernel

end Sol.Tc.GemmOutE
