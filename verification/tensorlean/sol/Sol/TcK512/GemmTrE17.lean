import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3400 to 3600 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_17 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 17) (ck 18) (tab 17) = true := by
  decide +kernel
