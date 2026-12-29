import Sol.TcK512.GemmLitE

/-! Kernel-checked last stretch of the GEMM's trace on a launch with partial edge tiles: steps
5400 to 5511, to the first of the epilogue's stores, where lanes take different branches. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_27 : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 111 (ck 27) cEndLE (tab 27) = true ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEndLE = none := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem ck_zero : cstEq (ck 0) cs0 = true := by decide +kernel

end Sol.TcK512.GemmRunE
