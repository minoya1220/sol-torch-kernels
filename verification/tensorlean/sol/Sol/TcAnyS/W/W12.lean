import Sol.TcAnyS.WalkK
/-! Kernel-checked positions of the symbolic-K trace, steps 2400 to 2600 (inside trip 2). -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walk_12 : walkOK 200 (ck 12) (ck 13) = true := by
  decide +kernel
end Sol.TcAnyS.K
