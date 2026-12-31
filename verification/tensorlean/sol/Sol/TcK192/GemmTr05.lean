import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1000 to 1200 of the trace. -/
theorem Sol.TcK192.stretch_05 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 5) (ck 6) (tab 5) = true := by
  decide +kernel
