import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2400 to 2600 of the trace. -/
theorem Sol.TcK192.stretch_12 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 12) (ck 13) (tab 12) = true := by
  decide +kernel
