import Sol.TcAnyS.WalkK
/-! Kernel-checked positions of the symbolic-K trace, steps 2800 to 2978 (to one trip after step 2400). -/
namespace Sol.TcAnyS.K
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

/-- The state at step 2978, one trip after step 2400. -/
def s2978 : CSt := (cstepN Sol.Tc.Gemm.body iex (decS 16) 178 (ck 14)).getD cs0

set_option maxHeartbeats 0 in
theorem walk_14 : walkOK 178 (ck 14) s2978 = true := by
  decide +kernel
end Sol.TcAnyS.K
