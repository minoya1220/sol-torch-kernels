import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1000 to 1200 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_05 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 5) (ck 6) (tab 5) = true := by
  decide +kernel
