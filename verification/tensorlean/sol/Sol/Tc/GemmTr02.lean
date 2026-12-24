import Sol.Tc.GemmLit

/-! Kernel-checked stretch 2 of the GEMM's trace: steps 400 to 600. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_02 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 2) (ck 3) = true := by decide +kernel

end Sol.Tc.GemmRun
