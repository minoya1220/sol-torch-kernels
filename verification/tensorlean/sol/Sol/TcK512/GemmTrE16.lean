import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 16 of the GEMM's trace on a launch with partial edge tiles: steps
3200 to 3400. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_16 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 16) (ck 17) (tab 16) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
