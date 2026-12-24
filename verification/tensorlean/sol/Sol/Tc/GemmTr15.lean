import Sol.Tc.GemmLit

/-! Kernel-checked stretch 15 of the GEMM's trace: steps 3000 to 3200. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_15 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 15) (ck 16) = true := by decide +kernel

end Sol.Tc.GemmRun
