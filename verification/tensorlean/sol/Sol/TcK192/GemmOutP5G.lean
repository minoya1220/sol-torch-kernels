import Sol.TcK192.GemmOutTabG

namespace Sol.TcK192.GemmOutG
open Sol.Tc

set_option maxRecDepth 100000 in
/-- The output check for threads 80 to 95. -/
theorem outPart_5 : outPart 5 = true := by decide +kernel

end Sol.TcK192.GemmOutG
