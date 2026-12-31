import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3800 to 4000 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_19 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 19) (ck 20) (tab 19) = true := by
  decide +kernel
