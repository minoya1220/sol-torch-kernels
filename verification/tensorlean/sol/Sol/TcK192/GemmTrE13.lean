import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2600 to 2621 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_13 : stretchTabOK Gemm.body iex decAllE ginfo 21 (ck 13) cEndLE (tab 13) = true := by
  decide +kernel
