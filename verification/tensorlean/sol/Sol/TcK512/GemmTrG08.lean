import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 8 of the GEMM's trace: steps 1600 to 1800. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_08 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 8) (ck 9) (tab 8) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
