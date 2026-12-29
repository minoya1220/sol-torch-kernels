import Sol.TcK192.GemmLitG

/-! Kernel-checked stretch 10 of the GEMM's trace: steps 2000 to 2200. -/

namespace Sol.TcK192.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_10 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 10) (ck 11) (tab 10) = true := by
  decide +kernel

end Sol.TcK192.GemmRunG
