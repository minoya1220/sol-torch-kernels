import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4400 to 4600 of the trace. -/
theorem Sol.TcK512.stretch_22 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 22) (ck 23) (tab 22) = true := by
  decide +kernel
