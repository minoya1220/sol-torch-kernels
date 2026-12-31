import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 12 of the GEMM's trace: steps 2400 to 2600. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_12 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 12) (ck 13) (tab 12) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
