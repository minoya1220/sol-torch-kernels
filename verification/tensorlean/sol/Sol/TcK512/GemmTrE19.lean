import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 19 of the GEMM's trace on a launch with partial edge tiles: steps
3800 to 4000. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_19 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 19) (ck 20) (tab 19) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
