import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1400 to 1600 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_07 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 7) (ck 8) (tab 7) = true := by
  decide +kernel
