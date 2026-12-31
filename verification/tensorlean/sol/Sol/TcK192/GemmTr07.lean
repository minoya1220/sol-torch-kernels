import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1400 to 1600 of the trace. -/
theorem Sol.TcK192.stretch_07 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 7) (ck 8) (tab 7) = true := by
  decide +kernel
