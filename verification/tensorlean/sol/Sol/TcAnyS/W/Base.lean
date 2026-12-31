import Sol.TcAnyS.WalkK
/-! Kernel-checked base of the symbolic-K trip shift: the state at step 4134 (three trips after step 2400)
is related to the one at step 2400. -/
namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

/-- The state at step 4134. -/
def s4134 : CSt := (cstepN Sol.Tc.Gemm.body iex (decS 16) 134 (ck 20)).getD cs0

set_option maxHeartbeats 0 in
theorem base_ok : (decide ((ck 12).fr = s4134.fr) && (ck 12).exited == s4134.exited &&
    tripRelB (ck 12).regs s4134.regs) = true := by
  decide +kernel

theorem base_rel : CRel TripRel (ck 12) s4134 := by
  have h := base_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, tripRel_of h.2⟩
end Sol.TcAnyS.K
