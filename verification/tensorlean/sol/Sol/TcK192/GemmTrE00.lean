import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 0 to 200 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_00 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 0) (ck 1) (tab 0) = true := by
  decide +kernel
