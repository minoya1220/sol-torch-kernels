import Sol.TcAnyM.WalkM
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 3400 to 3500. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
def s3500 : CSt := (cstepN Sol.Tc.Gemm.body iex (decS 16) 100 (ck 17)).getD cs0
set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem walkM_17a : walkOKM 100 (ck 17) s3500 = true := by
  decide +kernel
end Sol.TcAnyM
