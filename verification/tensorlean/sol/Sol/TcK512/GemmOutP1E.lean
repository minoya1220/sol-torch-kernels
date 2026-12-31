import Sol.TcK512.GemmOutPSE

namespace Sol.TcK512.GemmOutE
open Sol.Tc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 16 to 19. -/
theorem outPartE_1_0 : outPartES 16 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 20 to 23. -/
theorem outPartE_1_1 : outPartES 20 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 24 to 27. -/
theorem outPartE_1_2 : outPartES 24 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The edge output check for threads 28 to 31. -/
theorem outPartE_1_3 : outPartES 28 4 = true := by decide +kernel

/-- The edge output check for threads 16 to 31. -/
theorem outPartE_1 : outPartE 1 = true := outPartE_of fun i hi => by
  interval_cases i
  exacts [outPartE_1_0, outPartE_1_1, outPartE_1_2, outPartE_1_3]

end Sol.TcK512.GemmOutE
