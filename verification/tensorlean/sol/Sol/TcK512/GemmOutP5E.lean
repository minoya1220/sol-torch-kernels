import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 80 to 83. -/
theorem outPartE_5_0 : outPartES 80 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 84 to 87. -/
theorem outPartE_5_1 : outPartES 84 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 88 to 91. -/
theorem outPartE_5_2 : outPartES 88 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 92 to 95. -/
theorem outPartE_5_3 : outPartES 92 4 = true := by decide +kernel

/-- The edge output check for threads 80 to 95. -/
theorem outPartE_5 : outPartE 5 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_5_0, outPartE_5_1, outPartE_5_2, outPartE_5_3]

end Sol.TcK512.GemmOutE
