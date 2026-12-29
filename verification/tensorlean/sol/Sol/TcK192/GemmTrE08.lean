import Sol.TcK192.GemmLitE

/-! Kernel-checked stretch 8 of the GEMM's trace on a launch with partial edge tiles: steps
1600 to 1800. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_08 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 8) (ck 9) (tab 8) = true := by
  decide +kernel

end Sol.TcK192.GemmRunE
