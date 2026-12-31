import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4800 to 5000 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_24 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 24) (ck 25) (tab 24) = true := by
  decide +kernel
