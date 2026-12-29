import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 15 of the GEMM's trace: steps 3000 to 3200. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_15 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 15) (ck 16) (tab 15) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
