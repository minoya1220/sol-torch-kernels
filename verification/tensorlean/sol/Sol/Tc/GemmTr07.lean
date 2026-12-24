import Sol.Tc.GemmLit

/-! Kernel-checked stretch 7 of the GEMM's trace: steps 1400 to 1600. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_07 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 7) (ck 8) = true := by decide +kernel

end Sol.Tc.GemmRun
