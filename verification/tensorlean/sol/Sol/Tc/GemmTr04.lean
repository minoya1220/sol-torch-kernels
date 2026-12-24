import Sol.Tc.GemmLit

/-! Kernel-checked stretch 4 of the GEMM's trace: steps 800 to 1000. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_04 : stretchOK Sol.Tc.Gemm.body iex decAll 200 (ck 4) (ck 5) = true := by decide +kernel

end Sol.Tc.GemmRun
