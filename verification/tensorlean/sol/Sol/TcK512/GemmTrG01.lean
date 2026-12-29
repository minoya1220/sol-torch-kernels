import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 1 of the GEMM's trace: steps 200 to 400. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_01 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 1) (ck 2) (tab 1) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
