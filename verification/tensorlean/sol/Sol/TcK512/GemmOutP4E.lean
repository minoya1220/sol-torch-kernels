import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 64 to 67. -/
theorem outPartE_4_0 : outPartES 64 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 68 to 71. -/
theorem outPartE_4_1 : outPartES 68 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 72 to 75. -/
theorem outPartE_4_2 : outPartES 72 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 76 to 79. -/
theorem outPartE_4_3 : outPartES 76 4 = true := by decide +kernel

/-- The edge output check for threads 64 to 79. -/
theorem outPartE_4 : outPartE 4 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_4_0, outPartE_4_1, outPartE_4_2, outPartE_4_3]

end Sol.TcK512.GemmOutE
