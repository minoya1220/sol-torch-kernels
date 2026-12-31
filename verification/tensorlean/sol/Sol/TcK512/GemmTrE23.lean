import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 23 of the GEMM's trace on a launch with partial edge tiles: steps
4600 to 4800. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_23 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 23) (ck 24) (tab 23) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
