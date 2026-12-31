import Sol.TcAnyM.WalkM
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 3600 to 3800. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_18 : walkOKM 200 (ck 18) (ck 19) = true := by
  decide +kernel
end Sol.TcAnyM
