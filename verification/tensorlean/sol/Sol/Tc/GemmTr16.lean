import Sol.Tc.GemmLit

/-! Kernel-checked last stretch of the GEMM's trace: steps 3200 to 3276, where the continuation is
empty. -/

namespace Sol.Tc.GemmRun
open Sol.Tc.SymTc

/-- The last stretch reaches a state with nothing left to run. -/
def lastOK : Bool :=
  match cstepN Sol.Tc.Gemm.body iex decAll 76 (ck 16) with
  | some c => c.fr.isEmpty
  | none => false

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_16 : lastOK = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.Tc.GemmRun
