import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 112 to 115. -/
theorem outPartE_7_0 : outPartES 112 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 116 to 119. -/
theorem outPartE_7_1 : outPartES 116 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 120 to 123. -/
theorem outPartE_7_2 : outPartES 120 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 124 to 127. -/
theorem outPartE_7_3 : outPartES 124 4 = true := by decide +kernel

/-- The edge output check for threads 112 to 127. -/
theorem outPartE_7 : outPartE 7 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_7_0, outPartE_7_1, outPartE_7_2, outPartE_7_3]

end Sol.TcK512.GemmOutE
