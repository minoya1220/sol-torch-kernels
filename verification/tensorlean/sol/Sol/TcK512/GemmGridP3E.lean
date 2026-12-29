import Sol.TcK512.GemmGridDefE

namespace Sol.TcK512.GemmGridE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output-write and copy-source checks for threads 96 to 127. -/
theorem thOK_3 : thOK 3 = true := by decide +kernel

end Sol.TcK512.GemmGridE
