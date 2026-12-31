import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 9 of the GEMM's trace on a launch with partial edge tiles: steps
1800 to 2000, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_09 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 9) (ck 10) (tab 9) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
