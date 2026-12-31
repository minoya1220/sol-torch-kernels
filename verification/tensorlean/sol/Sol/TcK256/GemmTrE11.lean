import Sol.TcK256.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2200 to 2400 of the edge tiles' shared trace. -/
theorem Sol.TcK256.stretchE_11 : stretchTabOK Gemm.body iex decAllE ginfo 200 (ck 11) (ck 12) (tab 11) = true := by
  decide +kernel
