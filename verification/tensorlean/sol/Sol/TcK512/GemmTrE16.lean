import Sol.TcK512.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3200 to 3400 of the edge tiles' shared trace. -/
theorem Sol.TcK512.stretchE_16 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 16) (ck 17) (tab 16) = true := by
  decide +kernel
