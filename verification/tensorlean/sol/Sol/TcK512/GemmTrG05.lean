import Sol.TcK512.GemmLitG

/-! Kernel-checked stretch 5 of the GEMM's trace: steps 1000 to 1200. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_05 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 5) (ck 6) (tab 5) = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
