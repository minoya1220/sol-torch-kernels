import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3600 to 3800 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_18 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 18) (ck 19) (tab 18) = true := by
  decide +kernel
