import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 80 to 83. -/
theorem outPart_5_0 : outPartS 80 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 84 to 87. -/
theorem outPart_5_1 : outPartS 84 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 88 to 91. -/
theorem outPart_5_2 : outPartS 88 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 92 to 95. -/
theorem outPart_5_3 : outPartS 92 4 = true := by decide +kernel

/-- The output check for threads 80 to 95. -/
theorem outPart_5 : outPart 5 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_5_0, outPart_5_1, outPart_5_2, outPart_5_3]

end Sol.TcK512.GemmOutG
