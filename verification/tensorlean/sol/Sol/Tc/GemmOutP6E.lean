import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 96 to 111. -/
theorem outPartE_6 : outPartE 6 = true := by decide +kernel

end Sol.Tc.GemmOutE
