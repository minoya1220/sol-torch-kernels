import Sol.TcAny.TripBase
/-! Kernel-checked base of the trip shift: the state at step 3534 (one step into trip 4) is related to
the one at step 1800 (one step into trip 1, the recorded checkpoint). -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

/-- The state at step 3534. -/
def s3534 : CSt := (cstepN Sol.Tc.Gemm.body iex decAllG 134 (ck 17)).getD cs0

set_option maxHeartbeats 0 in
theorem base_ok : (decide ((ck 9).fr = s3534.fr) && (ck 9).exited == s3534.exited &&
    tripRelB (ck 9).regs s3534.regs) = true := by
  decide +kernel

theorem base_rel : CRel TripRel (ck 9) s3534 := by
  have h := base_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, tripRel_of h.2⟩
end Sol.TcAny
