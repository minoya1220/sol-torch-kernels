import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2800 to 3000 of the trace. -/
theorem Sol.TcK512.stretch_14 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 14) (ck 15) (tab 14) = true := by
  decide +kernel
