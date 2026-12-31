import Sol.TcAnyM.WalkM
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 2400 to 2600. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_12 : walkOKM 200 (ck 12) (ck 13) = true := by
  decide +kernel
end Sol.TcAnyM
