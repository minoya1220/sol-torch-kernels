import Sol.Tc.GemmLit

/-! Kernel-checked stretch 10 of the GEMM's trace: steps 2000 to 2200. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_10 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 10) (ck 11) = true := by decide +kernel

end Sol.Tc.GemmRun
