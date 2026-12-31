import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 13 of the GEMM's trace on a launch with partial edge tiles: steps
2600 to 2800, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_13 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 13) (ck 14) (tab 13) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
