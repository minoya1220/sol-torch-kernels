import Sol.Tc.GemmOutTabE

namespace Sol.Tc.GemmOutE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 80 to 95. -/
theorem outPartE_5 : outPartE 5 = true := by decide +kernel

end Sol.Tc.GemmOutE
