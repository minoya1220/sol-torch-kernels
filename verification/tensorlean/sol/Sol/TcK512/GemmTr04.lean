import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 800 to 1000 of the trace. -/
theorem Sol.TcK512.stretch_04 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 4) (ck 5) (tab 4) = true := by
  decide +kernel
