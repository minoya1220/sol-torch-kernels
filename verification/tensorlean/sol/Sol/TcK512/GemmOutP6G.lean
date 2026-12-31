import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 96 to 99. -/
theorem outPart_6_0 : outPartS 96 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 100 to 103. -/
theorem outPart_6_1 : outPartS 100 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 104 to 107. -/
theorem outPart_6_2 : outPartS 104 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 108 to 111. -/
theorem outPart_6_3 : outPartS 108 4 = true := by decide +kernel

/-- The output check for threads 96 to 111. -/
theorem outPart_6 : outPart 6 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_6_0, outPart_6_1, outPart_6_2, outPart_6_3]

end Sol.TcK512.GemmOutG
