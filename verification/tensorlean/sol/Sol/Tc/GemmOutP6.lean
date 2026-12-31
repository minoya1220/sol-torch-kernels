import Sol.Tc.GemmOutTab

namespace Sol.Tc.GemmOut

set_option maxRecDepth 100000 in
/-- The output check for threads 96 to 111. -/
theorem outPart_6 : outPart 6 = true := by decide +kernel

end Sol.Tc.GemmOut
