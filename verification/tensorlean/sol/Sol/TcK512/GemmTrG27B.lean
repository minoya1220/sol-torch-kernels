import Sol.TcK512.GemmTrG27A

/-! Kernel-checked second half of the last stretch: steps 5494 to 5588, to a state with nothing left
to run. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_27b : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 94 ckMidG cEndLG tab27bG = true ∧
    cEndLG.fr = [] := by
  decide +kernel

end Sol.TcK512.GemmRunG
