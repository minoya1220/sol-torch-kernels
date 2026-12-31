import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 5400 to 5588 of the trace. -/
theorem Sol.TcK512.stretch_27 : stretchTabOK Gemm.body iex decAllG ginfo 188 (ck 27) cEndLG (tab 27) = true := by
  decide +kernel
