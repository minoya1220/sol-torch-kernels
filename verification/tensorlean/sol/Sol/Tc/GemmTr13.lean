import Sol.Tc.GemmLit

/-! Kernel-checked stretch 13 of the GEMM's trace: steps 2600 to 2800. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_13 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 13) (ck 14) = true := by decide +kernel

end Sol.Tc.GemmRun
