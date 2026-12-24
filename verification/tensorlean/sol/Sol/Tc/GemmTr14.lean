import Sol.Tc.GemmLit

/-! Kernel-checked stretch 14 of the GEMM's trace: steps 2800 to 3000, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_14 : stretchTabOK Sol.Tc.Gemm.body iex decAll ginfo 200 (ck 14) (ck 15) (tab 14) = true := by
  decide +kernel

end Sol.Tc.GemmRun
