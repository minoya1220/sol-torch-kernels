import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4800 to 5000 of the trace. -/
theorem Sol.TcK512.stretch_24 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 24) (ck 25) (tab 24) = true := by
  decide +kernel
