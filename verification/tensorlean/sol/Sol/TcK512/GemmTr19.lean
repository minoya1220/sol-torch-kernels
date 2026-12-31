import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3800 to 4000 of the trace. -/
theorem Sol.TcK512.stretch_19 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 19) (ck 20) (tab 19) = true := by
  decide +kernel
