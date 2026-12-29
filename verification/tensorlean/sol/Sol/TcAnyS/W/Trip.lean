import Sol.TcAnyS.W.W12
import Sol.TcAnyS.W.W13
import Sol.TcAnyS.W.W14
import Sol.TcAnyS.W.Base
/-! # The trip lemma on the symbolic-K trace

With K a symbol (K = 64 (3 + k)) and the two K-dependent branches decided for 16 tiles, the trace from
step 4134 runs one trip (578 steps) to a state related to the one at step 2978: three trips on, the
trace is the renamed and shifted trace, the K-term registers included. Every position and the base
are checked by the kernel. -/
namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc

theorem walk_trip2 : walkOK 578 (ck 12) s2978 = true := by
  have h := walkOK_append (walkOK_append walk_12 walk_13) walk_14
  rw [show 200 + 200 + 178 = 578 from rfl] at h
  exact h

theorem trip_KS : ∃ b', cstepN Sol.Tc.Gemm.body iex (decK 16) 578 s4134 = some b' ∧ CRel TripRel s2978 b' :=
  trip_of_walk walk_trip2 base_rel

end Sol.TcAnyS.K
