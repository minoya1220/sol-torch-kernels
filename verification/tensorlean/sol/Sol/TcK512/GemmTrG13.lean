import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 13 of the GEMM's trace: steps 2600 to 2800. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_13 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 13) (ck 14) (tab 13) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
