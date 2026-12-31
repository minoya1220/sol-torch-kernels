import Sol.TcK256.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 1600 to 1800 of the trace. -/
theorem Sol.TcK256.stretch_08 : stretchTabOK Gemm.body iex decAllG ginfo 200 (ck 8) (ck 9) (tab 8) = true := by
  decide +kernel
