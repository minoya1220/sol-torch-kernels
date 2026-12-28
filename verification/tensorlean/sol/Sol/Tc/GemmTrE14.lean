import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 14 of the GEMM's trace on a launch with partial edge tiles: steps
2800 to 3000, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_14 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 14) (ck 15) (tab 14) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
