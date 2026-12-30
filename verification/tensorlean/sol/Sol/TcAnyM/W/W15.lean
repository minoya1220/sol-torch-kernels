import Sol.TcAnyM.WalkM
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 3000 to 3200. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_15 : walkOKM 200 (ck 15) (ck 16) = true := by
  decide +kernel
end Sol.TcAnyM
