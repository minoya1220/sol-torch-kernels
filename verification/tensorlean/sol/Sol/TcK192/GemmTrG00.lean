import Sol.TcK192.GemmLitG

/-! Kernel-checked stretch 0 of the GEMM's trace: steps 0 to 200. -/

namespace Sol.TcK192.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_00 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 0) (ck 1) (tab 0) = true := by
  decide +kernel

end Sol.TcK192.GemmRunG
