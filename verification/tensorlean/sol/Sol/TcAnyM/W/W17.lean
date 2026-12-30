import Sol.TcAnyM.W.W17b
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 3400 to 3600. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
theorem walkM_17 : walkOKM 200 (ck 17) (ck 18) = true := by
  have h := walkOKM_append walkM_17a walkM_17b
  rw [show 100 + 100 = 200 from rfl] at h
  exact h
end Sol.TcAnyM
