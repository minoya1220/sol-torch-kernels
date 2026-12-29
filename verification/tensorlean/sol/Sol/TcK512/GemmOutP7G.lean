import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 112 to 115. -/
theorem outPart_7_0 : outPartS 112 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 116 to 119. -/
theorem outPart_7_1 : outPartS 116 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 120 to 123. -/
theorem outPart_7_2 : outPartS 120 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 124 to 127. -/
theorem outPart_7_3 : outPartS 124 4 = true := by decide +kernel

/-- The output check for threads 112 to 127. -/
theorem outPart_7 : outPart 7 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_7_0, outPart_7_1, outPart_7_2, outPart_7_3]

end Sol.TcK512.GemmOutG
