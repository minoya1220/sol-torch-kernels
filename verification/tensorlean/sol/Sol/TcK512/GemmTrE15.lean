import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3000 to 3200 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_15 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 15) (ck 16) (tab 15) = true := by
  decide +kernel
