import Sol.TcK192.GemmOutTabG

namespace Sol.TcK192.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 48 to 63. -/
theorem outPart_3 : outPart 3 = true := by decide +kernel

end Sol.TcK192.GemmOutG
