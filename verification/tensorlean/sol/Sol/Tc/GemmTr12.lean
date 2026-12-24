import Sol.Tc.GemmLit

/-! Kernel-checked stretch 12 of the GEMM's trace: steps 2400 to 2600. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_12 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 12) (ck 13) = true := by decide +kernel

end Sol.Tc.GemmRun
