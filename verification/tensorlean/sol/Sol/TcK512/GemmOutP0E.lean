import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 0 to 3. -/
theorem outPartE_0_0 : outPartES 0 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 4 to 7. -/
theorem outPartE_0_1 : outPartES 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 8 to 11. -/
theorem outPartE_0_2 : outPartES 8 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 12 to 15. -/
theorem outPartE_0_3 : outPartES 12 4 = true := by decide +kernel

/-- The edge output check for threads 0 to 15. -/
theorem outPartE_0 : outPartE 0 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_0_0, outPartE_0_1, outPartE_0_2, outPartE_0_3]

end Sol.TcK512.GemmOutE
