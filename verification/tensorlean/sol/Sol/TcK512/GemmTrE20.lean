import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 20 of the GEMM's trace on a launch with partial edge tiles: steps
4000 to 4200. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_20 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 20) (ck 21) (tab 20) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
