import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2000 to 2200 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_10 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 10) (ck 11) (tab 10) = true := by
  decide +kernel
