import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 112 to 127. -/
theorem outPartE_7 : outPartE 7 = true := by decide +kernel

end Sol.Tc.GemmOutE
