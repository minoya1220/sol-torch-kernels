import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 12 of the GEMM's trace on a launch with partial edge tiles: steps
2400 to 2600, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_12 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 12) (ck 13) (tab 12) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
