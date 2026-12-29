import Sol.TcK512.GemmOutPS

namespace Sol.TcK512.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 16 to 19. -/
theorem outPart_1_0 : outPartS 16 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 20 to 23. -/
theorem outPart_1_1 : outPartS 20 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 24 to 27. -/
theorem outPart_1_2 : outPartS 24 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The output check for threads 28 to 31. -/
theorem outPart_1_3 : outPartS 28 4 = true := by decide +kernel

/-- The output check for threads 16 to 31. -/
theorem outPart_1 : outPart 1 = true := outPart_of fun i hi => by
  interval_cases i
  exacts [outPart_1_0, outPart_1_1, outPart_1_2, outPart_1_3]

end Sol.TcK512.GemmOutG
