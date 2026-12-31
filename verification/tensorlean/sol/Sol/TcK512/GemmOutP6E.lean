import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 96 to 99. -/
theorem outPartE_6_0 : outPartES 96 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 100 to 103. -/
theorem outPartE_6_1 : outPartES 100 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 104 to 107. -/
theorem outPartE_6_2 : outPartES 104 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 108 to 111. -/
theorem outPartE_6_3 : outPartES 108 4 = true := by decide +kernel

/-- The edge output check for threads 96 to 111. -/
theorem outPartE_6 : outPartE 6 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_6_0, outPartE_6_1, outPartE_6_2, outPartE_6_3]

end Sol.TcK512.GemmOutE
