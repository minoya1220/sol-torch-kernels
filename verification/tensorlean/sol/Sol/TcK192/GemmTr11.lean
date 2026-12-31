import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2200 to 2400 of the trace. -/
theorem Sol.TcK192.stretch_11 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 11) (ck 12) (tab 11) = true := by
  decide +kernel
