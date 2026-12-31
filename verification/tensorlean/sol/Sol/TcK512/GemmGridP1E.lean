import Sol.TcK512.GemmGridDefE

namespace Sol.TcK512.GemmGridE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output-write and copy-source checks for threads 32 to 63. -/
theorem thOK_1 : thOK 1 = true := by decide +kernel

end Sol.TcK512.GemmGridE
