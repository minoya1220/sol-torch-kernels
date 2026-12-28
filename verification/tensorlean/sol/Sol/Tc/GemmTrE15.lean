import Sol.Tc.GemmLitE

/-! Kernel-checked last stretch of the GEMM's trace on a launch with partial edge tiles: steps
3000 to 3199, with its table, to the first of the epilogue's stores, where lanes take different
branches (no step). -/

namespace Sol.Tc.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_15 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 199 (ck 15) cEndLE (tab 15) = true ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEndLE = none := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.Tc.GemmRunE
