import Sol.TcK512.GemmLit
import Sol.Tc.GemmKernelG
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRunG

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Sol.TcK512

-- The state after step 5494, halfway through the last stretch: the epilogue, checked in two parts because it
-- does not fit in 15 GB of memory at once.
#lit Sol.TcK512.midL : CSt := (cstepN Gemm.body iex decAllG 94 (ck 27)).getD cs0

theorem stretch_27a : stretchTabOK Gemm.body iex decAllG ginfo 94 (ck 27) midL ((tab 27).take 94) = true := by
  decide +kernel

theorem stretch_27b : stretchTabOK Gemm.body iex decAllG ginfo 94 midL cEndLG ((tab 27).drop 94) = true := by
  decide +kernel

/-- Steps 5400 to 5588 of the trace. -/
theorem stretch_27 : stretchTabOK Gemm.body iex decAllG ginfo 188 (ck 27) cEndLG (tab 27) = true := by
  rw [← List.take_append_drop 94 (tab 27)]; exact stretchTabOK_append stretch_27a stretch_27b

end Sol.TcK512
