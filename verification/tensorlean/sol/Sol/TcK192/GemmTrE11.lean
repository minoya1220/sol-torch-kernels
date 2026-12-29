import Sol.TcK192.GemmLitE

/-! Kernel-checked stretch 11 of the GEMM's trace on a launch with partial edge tiles: steps
2200 to 2400. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_11 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 11) (ck 12) (tab 11) = true := by
  decide +kernel

end Sol.TcK192.GemmRunE
