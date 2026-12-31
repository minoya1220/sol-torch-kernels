import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 10 of the GEMM's trace on a launch with partial edge tiles: steps
2000 to 2200, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_10 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 10) (ck 11) (tab 10) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
