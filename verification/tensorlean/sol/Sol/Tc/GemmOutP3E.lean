import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 48 to 63. -/
theorem outPartE_3 : outPartE 3 = true := by decide +kernel

end Sol.Tc.GemmOutE
