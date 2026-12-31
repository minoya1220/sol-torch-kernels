import Sol.TcK192.GemmLit
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps 2600 to 2698 of the trace. -/
theorem Sol.TcK192.stretch_13 : stretchTabOK Gemm.body iex decAllG ginfo 98 (ck 13) cEndLG (tab 13) = true := by
  decide +kernel
