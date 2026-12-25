import Sol.Tc.GemmLitG

/-! Kernel-checked stretch 8 of the GEMM's trace: steps 1600 to 1800, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_08 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 8) (ck 9) (tab 8) = true := by
  decide +kernel

end Sol.Tc.GemmRunG
