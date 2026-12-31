import Sol.TcK256.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 3200 to 3276 of the trace. -/
theorem Sol.TcK256.stretch_16 : stretchTabOK Gemm.body iex decAllG ginfo 76 (ck 16) cEndLG (tab 16) = true := by
  decide +kernel
