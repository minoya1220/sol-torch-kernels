import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 18 of the GEMM's trace: steps 3600 to 3800. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_18 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 18) (ck 19) (tab 18) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
