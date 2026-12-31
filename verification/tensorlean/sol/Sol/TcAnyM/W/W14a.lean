import Sol.TcAnyM.WalkM
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 2800 to 2900. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
def s2900 : CSt := (cstepN Sol.Tc.Gemm.body iex (decS 16) 100 (ck 14)).getD cs0
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_14a : walkOKM 100 (ck 14) s2900 = true := by
  decide +kernel
end Sol.TcAnyM
