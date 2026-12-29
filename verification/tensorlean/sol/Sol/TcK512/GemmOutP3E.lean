import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 48 to 51. -/
theorem outPartE_3_0 : outPartES 48 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 52 to 55. -/
theorem outPartE_3_1 : outPartES 52 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 56 to 59. -/
theorem outPartE_3_2 : outPartES 56 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 60 to 63. -/
theorem outPartE_3_3 : outPartES 60 4 = true := by decide +kernel

/-- The edge output check for threads 48 to 63. -/
theorem outPartE_3 : outPartE 3 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_3_0, outPartE_3_1, outPartE_3_2, outPartE_3_3]

end Sol.TcK512.GemmOutE
