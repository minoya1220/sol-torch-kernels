import Sol.Tc.GemmLitE

/-! Kernel-checked stretch 4 of the GEMM's trace on a launch with partial edge tiles: steps
800 to 1000, with the table of what each place on the way runs. -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_04 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck 4) (ck 5) (tab 4) = true := by
  decide +kernel

end Sol.Tc.GemmRunE
