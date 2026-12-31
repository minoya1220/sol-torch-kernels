import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 4200 to 4400 of the trace. -/
theorem Sol.TcK512.stretch_21 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 21) (ck 22) (tab 21) = true := by
  decide +kernel
