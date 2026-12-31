import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 0 to 200 of the trace. -/
theorem Sol.TcK192.stretch_00 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 0) (ck 1) (tab 0) = true := by
  decide +kernel
