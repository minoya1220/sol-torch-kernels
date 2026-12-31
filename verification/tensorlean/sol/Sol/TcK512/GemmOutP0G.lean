import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 0 to 3. -/
theorem outPart_0_0 : outPartS 0 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 4 to 7. -/
theorem outPart_0_1 : outPartS 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 8 to 11. -/
theorem outPart_0_2 : outPartS 8 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 12 to 15. -/
theorem outPart_0_3 : outPartS 12 4 = true := by decide +kernel

/-- The output check for threads 0 to 15. -/
theorem outPart_0 : outPart 0 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_0_0, outPart_0_1, outPart_0_2, outPart_0_3]

end Sol.TcK512.GemmOutG
