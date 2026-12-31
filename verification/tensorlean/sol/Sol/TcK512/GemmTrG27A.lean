import Sol.TcK512.GemmTrG27L

/-! Kernel-checked first half of the last stretch: steps 5400 to 5494. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem stretch_27a : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 94 (ck 27) ckMidG tab27aG = true := by
  decide +kernel

end Sol.TcK512.GemmRunG
