import Sol.TcAnyM.WalkM
import Sol.TcAnyS.W.Base
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 4000 to 4134. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc Sol.TcAnyS.K
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_20 : walkOKM 134 (ck 20) s4134 = true := by
  decide +kernel
end Sol.TcAnyM
