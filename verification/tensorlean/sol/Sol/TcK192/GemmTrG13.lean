import Sol.TcK192.GemmLitG

/-! Kernel-checked last stretch of the GEMM's trace: steps 2600 to 2698, to a state with nothing left to run. -/

namespace Sol.TcK192.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_13 : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 98 (ck 13) cEndLG (tab 13) = true ∧
    cEndLG.fr = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.TcK192.GemmRunG
