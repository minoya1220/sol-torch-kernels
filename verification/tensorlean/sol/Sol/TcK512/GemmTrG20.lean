import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 20 of the GEMM's trace: steps 4000 to 4200. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_20 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 20) (ck 21) (tab 20) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
