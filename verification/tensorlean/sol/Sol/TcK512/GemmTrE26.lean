import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 5200 to 5400 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_26 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 26) (ck 27) (tab 26) = true := by
  decide +kernel
