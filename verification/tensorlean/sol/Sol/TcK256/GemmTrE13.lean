import Sol.TcK256.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2600 to 2800 of the edge tiles' shared trace. -/
theorem Sol.TcK256.stretchE_13 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 13) (ck 14) (tab 13) = true := by
  decide +kernel
