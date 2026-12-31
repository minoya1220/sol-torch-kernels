import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 400 to 600 of the trace. -/
theorem Sol.TcK512.stretch_02 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 2) (ck 3) (tab 2) = true := by
  decide +kernel
