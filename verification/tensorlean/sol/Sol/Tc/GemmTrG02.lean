import Sol.Tc.GemmLitG

/-! Kernel-checked stretch 2 of the GEMM's trace: steps 400 to 600, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_02 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 2) (ck 3) (tab 2) = true := by
  decide +kernel

end Sol.Tc.GemmRunG
