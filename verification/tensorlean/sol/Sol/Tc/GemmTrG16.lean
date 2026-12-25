import Sol.Tc.GemmLitG

/-! Kernel-checked last stretch of the GEMM's trace: steps 3200 to 3276, with its table, to a state
with nothing left to run. -/

namespace Sol.Tc.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_16 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 76 (ck 16) cEndLG (tab 16) = true ∧
    cEndLG.fr = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.Tc.GemmRunG
