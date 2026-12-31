import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3600 to 3800 of the trace. -/
theorem Sol.TcK512.stretch_18 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 18) (ck 19) (tab 18) = true := by
  decide +kernel
