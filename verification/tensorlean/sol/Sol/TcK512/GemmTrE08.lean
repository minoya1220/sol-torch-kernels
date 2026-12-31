import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1600 to 1800 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_08 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 8) (ck 9) (tab 8) = true := by
  decide +kernel
