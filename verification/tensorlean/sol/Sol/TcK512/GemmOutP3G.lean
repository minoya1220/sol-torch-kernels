import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 48 to 51. -/
theorem outPart_3_0 : outPartS 48 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 52 to 55. -/
theorem outPart_3_1 : outPartS 52 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 56 to 59. -/
theorem outPart_3_2 : outPartS 56 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 60 to 63. -/
theorem outPart_3_3 : outPartS 60 4 = true := by decide +kernel

/-- The output check for threads 48 to 63. -/
theorem outPart_3 : outPart 3 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_3_0, outPart_3_1, outPart_3_2, outPart_3_3]

end Sol.TcK512.GemmOutG
