import Sol.TcAnyM.W.W17a
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 3500 to 3600. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_17b : walkOKM 100 s3500 (ck 18) = true := by
  decide +kernel
end Sol.TcAnyM
