import Sol.TcK192.GemmLitE

/-! Kernel-checked last stretch of the GEMM's trace on a launch with partial edge tiles: steps
2600 to 2621, to the first of the epilogue's stores, where lanes take different branches. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_13 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 21 (ck 13) cEndLE (tab 13) = true ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEndLE = none := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.TcK192.GemmRunE
