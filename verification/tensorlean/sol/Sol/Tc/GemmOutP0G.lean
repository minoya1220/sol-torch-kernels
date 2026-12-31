import Sol.Tc.GemmOutTabG

namespace Sol.Tc.GemmOutG

set_option maxRecDepth 100000 in
/-- The output check for threads 0 to 15. -/
theorem outPart_0 : outPart 0 = true := by decide +kernel

end Sol.Tc.GemmOutG
