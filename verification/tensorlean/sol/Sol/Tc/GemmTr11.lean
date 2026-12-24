import Sol.Tc.GemmLit

/-! Kernel-checked stretch 11 of the GEMM's trace: steps 2200 to 2400. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_11 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 11) (ck 12) = true := by decide +kernel

end Sol.Tc.GemmRun
