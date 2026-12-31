import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 32 to 35. -/
theorem outPartE_2_0 : outPartES 32 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 36 to 39. -/
theorem outPartE_2_1 : outPartES 36 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 40 to 43. -/
theorem outPartE_2_2 : outPartES 40 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 44 to 47. -/
theorem outPartE_2_3 : outPartES 44 4 = true := by decide +kernel

/-- The edge output check for threads 32 to 47. -/
theorem outPartE_2 : outPartE 2 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_2_0, outPartE_2_1, outPartE_2_2, outPartE_2_3]

end Sol.TcK512.GemmOutE
