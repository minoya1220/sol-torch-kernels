import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 25 of the GEMM's trace: steps 5000 to 5200. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_25 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 25) (ck 26) (tab 25) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
