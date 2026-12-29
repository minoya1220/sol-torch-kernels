import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 17 of the GEMM's trace on a launch with partial edge tiles: steps
3400 to 3600. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_17 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 17) (ck 18) (tab 17) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
