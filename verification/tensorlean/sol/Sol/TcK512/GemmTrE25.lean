import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 5000 to 5200 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_25 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 25) (ck 26) (tab 25) = true := by
  decide +kernel
