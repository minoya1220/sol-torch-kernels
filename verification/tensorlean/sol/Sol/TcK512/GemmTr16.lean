import Sol.TcK512.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3200 to 3400 of the trace. -/
theorem Sol.TcK512.stretch_16 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 16) (ck 17) (tab 16) = true := by
  decide +kernel
