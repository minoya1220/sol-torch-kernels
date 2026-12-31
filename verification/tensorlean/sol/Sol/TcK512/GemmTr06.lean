import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1200 to 1400 of the trace. -/
theorem Sol.TcK512.stretch_06 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 6) (ck 7) (tab 6) = true := by
  decide +kernel
