import Sol.TcK512.GemmLitE

/-! Kernel-checked stretch 24 of the GEMM's trace on a launch with partial edge tiles: steps
4800 to 5000. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_24 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 24) (ck 25) (tab 24) = true := by
  decide +kernel

end Sol.TcK512.GemmRunE
