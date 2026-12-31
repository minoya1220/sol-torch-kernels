import Sol.Tc.GemmOutTab

namespace Sol.Tc.GemmOut

set_option maxRecDepth 100000 in
/-- The output check for threads 32 to 47. -/
theorem outPart_2 : outPart 2 = true := by decide +kernel

end Sol.Tc.GemmOut
