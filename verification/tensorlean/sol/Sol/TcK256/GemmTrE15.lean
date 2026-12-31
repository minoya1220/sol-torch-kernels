import Sol.TcK256.GemmLitE
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3000 to 3199 of the edge tiles' shared trace. -/
theorem Sol.TcK256.stretchE_15 : stretchTabOK Gemm.body iex decAllE ginfo 199 (ck 15) cEndLE (tab 15) = true := by
  decide +kernel
