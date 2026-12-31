import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4600 to 4800 of the trace. -/
theorem Sol.TcK512.stretch_23 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 23) (ck 24) (tab 23) = true := by
  decide +kernel
