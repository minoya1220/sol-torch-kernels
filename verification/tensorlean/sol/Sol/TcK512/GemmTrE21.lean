import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4200 to 4400 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_21 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 21) (ck 22) (tab 21) = true := by
  decide +kernel
