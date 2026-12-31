import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1800 to 2000 of the trace. -/
theorem Sol.TcK192.stretch_09 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 9) (ck 10) (tab 9) = true := by
  decide +kernel
