import Sol.TcAnyS.W.TripT
import Sol.TcAnyS.W.C0
import Sol.TcAnyS.W.C1
import Sol.TcAnyS.W.C2
import Sol.TcAnyS.W.C3
import Sol.TcAnyS.W.C4
import Sol.TcAnyS.W.C5
import Sol.TcAnyS.W.C6
import Sol.TcAnyS.W.G20b
/-! # The symbolic-K trip lemma on the trace from its start, for every tile count from 9 to 1003

For `9 ≤ T ≤ 1003`, the trace for `T` tiles from the GEMM's start reaches the state `ck 12` at step 2400
and `s4134` at step 4134; one trip from the second is the trip from the first, three trips on, renamed
and shifted as `TripRel` says. -/
namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc
set_option maxRecDepth 100000

theorem ck0_eq : ck 0 = cs0 := cstEq_eq (by decide +kernel)

theorem chunks_ok : ∀ j < 21, chunkOK j = true
  | 0, _ => chunk_0
  | 1, _ => chunk_1
  | 2, _ => chunk_2
  | 3, _ => chunk_3
  | 4, _ => chunk_4
  | 5, _ => chunk_5
  | 6, _ => chunk_6
  | 7, _ => chunk_7
  | 8, _ => chunk_8
  | 9, _ => chunk_9
  | 10, _ => chunk_10
  | 11, _ => chunk_11
  | 12, _ => chunk_12
  | 13, _ => chunk_13
  | 14, _ => chunk_14
  | 15, _ => chunk_15
  | 16, _ => chunk_16
  | 17, _ => chunk_17
  | 18, _ => chunk_18
  | 19, _ => chunk_19
  | 20, _ => chunk_20
  | _ + 21, h => absurd h (by omega)

theorem reach_ck12 {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    cstepN Sol.Tc.Gemm.body iex (decS T) 2400 cs0 = some (ck 12) := by
  rw [← ck0_eq]; exact prefix_T h9 h4 12 (fun j hj => chunks_ok j (by omega))

theorem reach_s4134 {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    cstepN Sol.Tc.Gemm.body iex (decS T) 4134 cs0 = some s4134 := by
  rw [show 4134 = 200 * 20 + 134 from rfl, cstepN_add, ← ck0_eq,
    prefix_T h9 h4 20 (fun j hj => chunks_ok j (by omega))]
  simp only [Option.bind_some]
  have h := guards_20b
  split at h
  · rename_i L hL
    obtain ⟨hg, hs⟩ := guardsTo_sound hL
    rw [cstepN_decS hg (fun e he => kAgree_le h9 h4 e (by
      have := List.all_eq_true.mp h e he; simpa using this)), hs]
  · cases h

/-- For every tile count `T` from 9 to 1003: the trace for `T` tiles reaches `ck 12` (step 2400) and
`s4134` (step 4134), and the trip from `s4134` is related to the trip from `ck 12`. -/
theorem trip_from_start {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    cstepN Sol.Tc.Gemm.body iex (decS T) 2400 cs0 = some (ck 12) ∧
    cstepN Sol.Tc.Gemm.body iex (decS T) 4134 cs0 = some s4134 ∧
    cstepN Sol.Tc.Gemm.body iex (decS T) 578 (ck 12) = some s2978 ∧
    ∃ b', cstepN Sol.Tc.Gemm.body iex (decS T) 578 s4134 = some b' ∧ CRel TripRel s2978 b' :=
  ⟨reach_ck12 h9 h4, reach_s4134 h9 h4, trip_KS_T h9 h4⟩

end Sol.TcAnyS.K
