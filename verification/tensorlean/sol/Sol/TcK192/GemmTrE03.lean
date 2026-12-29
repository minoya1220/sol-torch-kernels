import Sol.TcK192.GemmLitE

/-! Kernel-checked stretch 3 of the GEMM's trace on a launch with partial edge tiles: steps
600 to 800. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_03 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 3) (ck 4) (tab 3) = true := by
  decide +kernel

end Sol.TcK192.GemmRunE
