import Sol.Tc.GemmLitG

/-! Kernel-checked stretch 11 of the GEMM's trace: steps 2200 to 2400, with the table of
what each place on the way runs. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_11 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck 11) (ck 12) (tab 11) = true := by
  decide +kernel

end Sol.Tc.GemmRunG
