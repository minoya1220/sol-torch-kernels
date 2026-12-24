import Sol.Tc.GemmLit

/-! Kernel-checked stretch 5 of the GEMM's trace: steps 1000 to 1200. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_05 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 5) (ck 6) = true := by decide +kernel

end Sol.Tc.GemmRun
