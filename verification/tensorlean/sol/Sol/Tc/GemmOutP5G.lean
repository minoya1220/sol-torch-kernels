import Sol.Tc.GemmOutTabG

namespace Sol.Tc.GemmOutG

set_option maxRecDepth 100000 in
/-- The output check for threads 80 to 95. -/
theorem outPart_5 : outPart 5 = true := by decide +kernel

end Sol.Tc.GemmOutG
