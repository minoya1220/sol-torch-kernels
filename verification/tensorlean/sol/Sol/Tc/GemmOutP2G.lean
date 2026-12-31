import Sol.Tc.GemmOutTabG

namespace Sol.Tc.GemmOutG

set_option maxRecDepth 100000 in
/-- The output check for threads 32 to 47. -/
theorem outPart_2 : outPart 2 = true := by decide +kernel

end Sol.Tc.GemmOutG
