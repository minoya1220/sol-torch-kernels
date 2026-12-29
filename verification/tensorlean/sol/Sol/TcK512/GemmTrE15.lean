import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 15 of the GEMM's trace on a launch with partial edge tiles: steps
3000 to 3200. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_15 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 15) (ck 16) (tab 15) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
