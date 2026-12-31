import Sol.TcK192.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 800 to 1000 of the edge tiles' shared trace. -/
theorem Sol.TcK192.stretchE_04 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 4) (ck 5) (tab 4) = true := by
  decide +kernel
