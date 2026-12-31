import Sol.Tc.GemmGridDefE

namespace Sol.Tc.GemmGridE

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output-write and copy-source checks for threads 0 to 31. -/
theorem thOK_0 : thOK 0 = true := by decide +kernel

end Sol.Tc.GemmGridE
