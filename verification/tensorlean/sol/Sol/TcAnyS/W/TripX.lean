import Sol.TcAnyS.W.TripT2
import Sol.TcAnyS.TabX
/-! # The trip from the start with the extended tables

The same statement as `trip_from_start`, with the executor whose tables are extended to `M` occurrences
(any `M`): every checked run is a run with the extended tables. -/
namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc

theorem trip_from_start_X {T : Nat} (M : Nat) (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    cstepN Sol.Tc.Gemm.body (iexX M) (decS T) 2400 cs0 = some (ck 12) ∧
    cstepN Sol.Tc.Gemm.body (iexX M) (decS T) 4134 cs0 = some s4134 ∧
    cstepN Sol.Tc.Gemm.body (iexX M) (decS T) 578 (ck 12) = some s2978 ∧
    ∃ b', cstepN Sol.Tc.Gemm.body (iexX M) (decS T) 578 s4134 = some b' ∧ CRel TripRel s2978 b' := by
  have hi : ∀ pr gi r, iex pr gi = some r → iexX M pr gi = some r := fun _ _ _ h => iex_le_iexX M h
  obtain ⟨h1, h2, h3, b', h5, h6⟩ := trip_from_start h9 h4
  exact ⟨cstepN_mono hi h1, cstepN_mono hi h2, cstepN_mono hi h3, b', cstepN_mono hi h5, h6⟩

end Sol.TcAnyS.K
