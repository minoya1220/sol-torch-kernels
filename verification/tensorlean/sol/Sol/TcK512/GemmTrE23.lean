import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4600 to 4800 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_23 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 23) (ck 24) (tab 23) = true := by
  decide +kernel
