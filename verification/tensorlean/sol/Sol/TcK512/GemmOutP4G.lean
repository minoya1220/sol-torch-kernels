import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 64 to 67. -/
theorem outPart_4_0 : outPartS 64 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 68 to 71. -/
theorem outPart_4_1 : outPartS 68 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 72 to 75. -/
theorem outPart_4_2 : outPartS 72 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 76 to 79. -/
theorem outPart_4_3 : outPartS 76 4 = true := by decide +kernel

/-- The output check for threads 64 to 79. -/
theorem outPart_4 : outPart 4 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_4_0, outPart_4_1, outPart_4_2, outPart_4_3]

end Sol.TcK512.GemmOutG
