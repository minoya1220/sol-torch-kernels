import Sol.Tc.GemmOutTab

namespace Sol.Tc.GemmOut

set_option maxRecDepth 100000 in
/-- The output check for threads 112 to 127. -/
theorem outPart_7 : outPart 7 = true := by decide +kernel

end Sol.Tc.GemmOut
