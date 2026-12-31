import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 5200 to 5400 of the trace. -/
theorem Sol.TcK512.stretch_26 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 26) (ck 27) (tab 26) = true := by
  decide +kernel
