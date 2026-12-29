import Sol.TcK192.GemmOutTabG

namespace Sol.TcK192.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 112 to 127. -/
theorem outPart_7 : outPart 7 = true := by decide +kernel

end Sol.TcK192.GemmOutG
