import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 600 to 800 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_03 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 3) (ck 4) (tab 3) = true := by
  decide +kernel
