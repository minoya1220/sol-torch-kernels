import Sol.TcK192.GemmLitE

/-! Kernel-checked stretch 7 of the GEMM's trace on a launch with partial edge tiles: steps
1400 to 1600. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_07 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 7) (ck 8) (tab 7) = true := by
  decide +kernel

end Sol.TcK192.GemmRunE
