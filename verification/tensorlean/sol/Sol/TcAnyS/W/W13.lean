import Sol.TcAnyS.WalkK
/-! Kernel-checked positions of the symbolic-K trace, steps 2600 to 2800 (inside trip 2). -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walk_13 : walkOK 200 (ck 13) (ck 14) = true := by
  decide +kernel
end Sol.TcAnyS.K
