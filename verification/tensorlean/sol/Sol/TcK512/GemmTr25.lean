import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 5000 to 5200 of the trace. -/
theorem Sol.TcK512.stretch_25 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 25) (ck 26) (tab 25) = true := by
  decide +kernel
