import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2800 to 3000 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_14 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 14) (ck 15) (tab 14) = true := by
  decide +kernel
