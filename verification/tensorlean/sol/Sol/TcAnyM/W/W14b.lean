import Sol.TcAnyM.W.W14a
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 2900 to 3000. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_14b : walkOKM 100 s2900 (ck 15) = true := by
  decide +kernel
end Sol.TcAnyM
