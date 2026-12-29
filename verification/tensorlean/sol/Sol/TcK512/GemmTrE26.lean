import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 26 of the GEMM's trace on a launch with partial edge tiles: steps
5200 to 5400. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_26 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 26) (ck 27) (tab 26) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
