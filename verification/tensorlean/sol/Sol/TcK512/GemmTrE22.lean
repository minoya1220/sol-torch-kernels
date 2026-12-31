import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4400 to 4600 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_22 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 22) (ck 23) (tab 22) = true := by
  decide +kernel
