import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 16 to 31. -/
theorem outPartE_1 : outPartE 1 = true := by decide +kernel

end Sol.Tc.GemmOutE
