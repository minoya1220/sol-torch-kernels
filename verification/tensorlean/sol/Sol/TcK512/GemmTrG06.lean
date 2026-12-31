import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 6 of the GEMM's trace: steps 1200 to 1400. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_06 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 6) (ck 7) (tab 6) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
