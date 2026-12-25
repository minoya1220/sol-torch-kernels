import Sol.Tc.GemmLitG

/-! Kernel-checked stretch 3 of the GEMM's trace: steps 600 to 800, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_03 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 3) (ck 4) (tab 3) = true := by
  decide +kernel

end Sol.Tc.GemmRunG
