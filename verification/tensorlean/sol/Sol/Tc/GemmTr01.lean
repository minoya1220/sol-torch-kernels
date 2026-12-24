import Sol.Tc.GemmLit

/-! Kernel-checked stretch 1 of the GEMM's trace: steps 200 to 400. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_01 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 1) (ck 2) = true := by decide +kernel

end Sol.Tc.GemmRun
