import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1800 to 2000 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_09 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 9) (ck 10) (tab 9) = true := by
  decide +kernel
