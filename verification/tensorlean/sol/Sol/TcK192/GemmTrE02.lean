import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 400 to 600 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_02 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 2) (ck 3) (tab 2) = true := by
  decide +kernel
