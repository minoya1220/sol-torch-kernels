import Sol.TcAny.K512W.W09
import Sol.TcAny.K512W.W10
import Sol.TcAny.K512W.W11b
import Sol.TcAny.K512W.Base
/-! # The K = 512 trip lemma, end to end

From one step into trip 4 the trace runs 578 steps (one trip) to a state related, by the three-trip
relation, to the state one step into trip 2: the trace three trips on is the renamed, shifted trace.
Every step is covered by the per-shape lemmas, checked at each position by the kernel. -/
namespace Sol.TcAny
open Sol.TcK512.GemmRunG Sol.Tc.SymTc

theorem walk_trip1 : walkOK 578 (ck 9) s2378 = true := by
  have h := walkOK_append (walkOK_append walk_09 walk_10) walk_11b
  rw [show 200 + 200 + 178 = 578 from rfl] at h
  exact h

theorem trip_K512 : ∃ b', cstepN Sol.Tc.Gemm.body iex decAllG 578 s3534 = some b' ∧ CRel TripRel s2378 b' :=
  trip_of_walk walk_trip1 base_rel

end Sol.TcAny
