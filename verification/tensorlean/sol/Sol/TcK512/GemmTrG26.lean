import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 26 of the GEMM's trace: steps 5200 to 5400. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_26 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 26) (ck 27) (tab 26) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
