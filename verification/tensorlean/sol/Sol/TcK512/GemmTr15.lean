import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3000 to 3200 of the trace. -/
theorem Sol.TcK512.stretch_15 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 15) (ck 16) (tab 15) = true := by
  decide +kernel
