import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4000 to 4200 of the trace. -/
theorem Sol.TcK512.stretch_20 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 20) (ck 21) (tab 20) = true := by
  decide +kernel
