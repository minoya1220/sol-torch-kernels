import Sol.Tc.GemmLit

/-! Kernel-checked stretch 14 of the GEMM's trace: steps 2800 to 3000. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_14 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 14) (ck 15) = true := by decide +kernel

end Sol.Tc.GemmRun
