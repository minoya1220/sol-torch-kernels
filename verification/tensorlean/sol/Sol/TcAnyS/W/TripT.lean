import Sol.TcAnyS.W.Trip
import Sol.TcAnyS.W.G12
import Sol.TcAnyS.W.G20
import Sol.TcAnyS.W.G21
/-! # The symbolic-K trip lemma for every tile count from 9 to 1003

The two runs the trip lemma compares meet only the K guards `g45 3`, `g43 3` (from step 2400) and
`g45 6`, `g43 6` (from step 4134); for `9 ≤ T ≤ 1003` these decide as for 16 tiles, so the runs for `T`
tiles are the checked ones. -/
namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc

theorem kAgree {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (e : Bool × Nat)
    (he : e ∈ [(true, 3), (false, 3), (true, 6), (false, 6)]) : decK T (kTerm e) = decK 16 (kTerm e) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp only [kTerm]
  · rw [decK_g45 T 3 (by omega) h4 (by omega), decK_g45 16 3 (by omega) (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega
  · rw [decK_g43 T 3 (by omega) h4 (by omega), decK_g43 16 3 (by omega) (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega
  · rw [decK_g45 T 6 (by omega) h4 (by omega), decK_g45 16 6 (by omega) (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega
  · rw [decK_g43 T 6 (by omega) h4 (by omega), decK_g43 16 6 (by omega) (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega

/-- For any tile count `T` from 9 to 1003: one trip from step 2400 of the trace for `T` tiles reaches
`s2978`, and one trip from `s4134` reaches a state related to it three trips on. -/
theorem trip_KS_T {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    cstepN Sol.Tc.Gemm.body iex (decS T) 578 (ck 12) = some s2978 ∧
      ∃ b', cstepN Sol.Tc.Gemm.body iex (decS T) 578 s4134 = some b' ∧ CRel TripRel s2978 b' := by
  refine ⟨?_, ?_⟩
  · rw [cstepN_decS guards_12 (fun e he => kAgree h9 h4 e (by simp at he ⊢; tauto))]
    exact (walkOK_sound walk_trip2).1
  · have h := cstepN_decS_two (T := T) guards_20 guards_21
      (fun e he => kAgree h9 h4 e (by simp at he ⊢; tauto))
    rw [show 66 + 512 = 578 from rfl] at h
    rw [h]
    exact trip_KS
end Sol.TcAnyS.K
