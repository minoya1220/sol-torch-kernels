import Sol.Tc.GemmLit

/-! Kernel-checked stretch 8 of the GEMM's trace: steps 1600 to 1800. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_08 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 8) (ck 9) = true := by decide +kernel

end Sol.Tc.GemmRun
