import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3400 to 3600 of the trace. -/
theorem Sol.TcK512.stretch_17 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 17) (ck 18) (tab 17) = true := by
  decide +kernel
