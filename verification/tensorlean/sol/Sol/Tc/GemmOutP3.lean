import Sol.Tc.GemmOutTab

namespace Sol.Tc.GemmOut

set_option maxRecDepth 100000 in
/-- The output check for threads 48 to 63. -/
theorem outPart_3 : outPart 3 = true := by decide +kernel

end Sol.Tc.GemmOut
