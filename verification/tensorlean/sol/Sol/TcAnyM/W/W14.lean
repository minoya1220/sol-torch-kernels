import Sol.TcAnyM.W.W14b
/-! Kernel-checked positions of the symbolic-K trace for any multiple, steps 2800 to 3000. -/
namespace Sol.TcAnyM
open Sol.TcKS.GemmRunG Sol.Tc.SymTc
theorem walkM_14 : walkOKM 200 (ck 14) (ck 15) = true := by
  have h := walkOKM_append walkM_14a walkM_14b
  rw [show 100 + 100 = 200 from rfl] at h
  exact h
end Sol.TcAnyM
