import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 2 of the GEMM's trace on a launch with partial edge tiles: steps
400 to 600. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_02 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 2) (ck 3) (tab 2) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
