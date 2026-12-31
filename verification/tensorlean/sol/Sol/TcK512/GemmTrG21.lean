import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 21 of the GEMM's trace: steps 4200 to 4400. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_21 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 21) (ck 22) (tab 21) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
