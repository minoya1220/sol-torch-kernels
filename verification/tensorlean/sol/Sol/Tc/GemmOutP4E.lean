import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 64 to 79. -/
theorem outPartE_4 : outPartE 4 = true := by decide +kernel

end Sol.Tc.GemmOutE
