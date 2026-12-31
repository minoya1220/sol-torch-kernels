import Sol.TcAnyM.WalkM
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 3800 to 4000. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_19 : walkOKM 200 (ck 19) (ck 20) = true := by
  decide +kernel
end Sol.TcAnyM
