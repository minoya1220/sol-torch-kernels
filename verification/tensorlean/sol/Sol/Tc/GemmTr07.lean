import Sol.Tc.GemmLit

/-! Kernel-checked stretch 7 of the GEMM's trace: steps 1400 to 1600, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_07 : stretchTabOK Sol.Tc.Gemm.body iex decAll ginfo 200 (ck 7) (ck 8) (tab 7) = true := by
  decide +kernel

end Sol.Tc.GemmRun
