import Sol.Tc.GemmOutTab

namespace Sol.Tc.GemmOut

set_option maxRecDepth 100000 in
/-- The output check for threads 80 to 95. -/
theorem outPart_5 : outPart 5 = true := by decide +kernel

end Sol.Tc.GemmOut
