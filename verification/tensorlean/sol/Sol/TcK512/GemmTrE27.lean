import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 5400 to 5511 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_27 : stretchTabOK Gemm.body iex decAllE ginfo 111 (ck 27) cEndLE (tab 27) = true := by
  decide +kernel
