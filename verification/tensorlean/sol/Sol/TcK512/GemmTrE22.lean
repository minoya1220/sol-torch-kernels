import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 22 of the GEMM's trace on a launch with partial edge tiles: steps
4400 to 4600. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_22 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 22) (ck 23) (tab 22) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
