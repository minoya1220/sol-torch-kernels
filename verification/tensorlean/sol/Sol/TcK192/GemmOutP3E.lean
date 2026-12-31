import Sol.TcK192.GemmOutTabE

namespace Sol.TcK192.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The output check for threads 48 to 63. -/
theorem outPartE_3 : outPartE 3 = true := by decide +kernel

end Sol.TcK192.GemmOutE
