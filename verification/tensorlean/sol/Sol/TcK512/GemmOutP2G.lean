import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 32 to 35. -/
theorem outPart_2_0 : outPartS 32 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 36 to 39. -/
theorem outPart_2_1 : outPartS 36 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 40 to 43. -/
theorem outPart_2_2 : outPartS 40 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 44 to 47. -/
theorem outPart_2_3 : outPartS 44 4 = true := by decide +kernel

/-- The output check for threads 32 to 47. -/
theorem outPart_2 : outPart 2 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_2_0, outPart_2_1, outPart_2_2, outPart_2_3]

end Sol.TcK512.GemmOutG
