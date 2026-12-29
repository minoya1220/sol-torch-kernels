import Sol.TcK192.GemmOutTabG

namespace Sol.TcK192.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 16 to 31. -/
theorem outPart_1 : outPart 1 = true := by decide +kernel

end Sol.TcK192.GemmOutG
