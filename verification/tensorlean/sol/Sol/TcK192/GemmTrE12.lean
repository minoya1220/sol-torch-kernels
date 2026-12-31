import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2400 to 2600 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_12 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 12) (ck 13) (tab 12) = true := by
  decide +kernel
