import Sol.TcK192.GemmOutTabG

namespace Sol.TcK192.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 32 to 47. -/
theorem outPart_2 : outPart 2 = true := by decide +kernel

end Sol.TcK192.GemmOutG
