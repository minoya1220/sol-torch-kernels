import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 6 of the GEMM's trace on a launch with partial edge tiles: steps
1200 to 1400, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_06 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 6) (ck 7) (tab 6) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
