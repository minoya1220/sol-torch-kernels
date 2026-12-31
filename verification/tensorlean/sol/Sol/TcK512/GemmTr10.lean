import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2000 to 2200 of the trace. -/
theorem Sol.TcK512.stretch_10 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 10) (ck 11) (tab 10) = true := by
  decide +kernel
