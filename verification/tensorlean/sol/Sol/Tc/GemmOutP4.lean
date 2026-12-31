import Sol.Tc.GemmOutTab

namespace Sol.Tc.GemmOut

set_option maxRecDepth 100000 in
/-- The output check for threads 64 to 79. -/
theorem outPart_4 : outPart 4 = true := by decide +kernel

end Sol.Tc.GemmOut
