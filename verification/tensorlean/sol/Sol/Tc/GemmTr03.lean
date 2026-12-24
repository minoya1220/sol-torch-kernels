import Sol.Tc.GemmLit

/-! Kernel-checked stretch 3 of the GEMM's trace: steps 600 to 800. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_03 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 3) (ck 4) = true := by decide +kernel

end Sol.Tc.GemmRun
