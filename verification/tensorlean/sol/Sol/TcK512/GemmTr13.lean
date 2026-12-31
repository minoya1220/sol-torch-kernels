import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2600 to 2800 of the trace. -/
theorem Sol.TcK512.stretch_13 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 13) (ck 14) (tab 13) = true := by
  decide +kernel
