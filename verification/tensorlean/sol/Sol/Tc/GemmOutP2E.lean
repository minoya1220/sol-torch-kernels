import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 32 to 47. -/
theorem outPartE_2 : outPartE 2 = true := by decide +kernel

end Sol.Tc.GemmOutE
