import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4000 to 4200 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_20 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 20) (ck 21) (tab 20) = true := by
  decide +kernel
