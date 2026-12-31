import Sol.Tc.GemmLitG

/-! Kernel-checked stretch 1 of the GEMM's trace: steps 200 to 400, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_01 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 1) (ck 2) (tab 1) = true := by
  decide +kernel

end Sol.Tc.GemmRunG
