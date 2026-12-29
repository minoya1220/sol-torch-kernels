import Sol.TcK512.GemmLitG

/-! The last stretch of the full trace, cut in two halves of 94 steps: the middle state and the two
halves' tables, recorded from one run. One check of all 188 steps does not fit in 15 GB. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc.SymTc

set_option maxRecDepth 100000 in
#lit ckMidG : CSt := (cstepN Sol.Tc.Gemm.body iex decAllG 94 (ck 27)).getD cs0

set_option maxRecDepth 100000 in
#lit tab27aG : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabFrom 94 (ck 27)

set_option maxRecDepth 100000 in
#lit tab27bG : List ((Nat × Nat) × List Frame × Option Int × Option Int) := tabFrom 94 ckMidG

end Sol.TcK512.GemmRunG
