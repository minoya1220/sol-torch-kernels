import Sol.TcAnyS.TCong

/-! # The run before the checked trips, for every tile count

Stretches of 200 steps between the recorded checkpoints meet only K guards numbered at most 6; for
`9 ≤ T ≤ 1003` those decide as for 16 tiles, so the trace for `T` tiles passes the same checkpoints. -/

namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

theorem kAgree_le {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (e : Bool × Nat) (he : e.2 ≤ 6) :
    decK T (kTerm e) = decK 16 (kTerm e) := by
  obtain ⟨b, n⟩ := e
  simp only at he
  cases b <;> simp only [kTerm]
  · rw [decK_g43 T n (by omega) h4 (by omega), decK_g43 16 n (by omega) (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega
  · rw [decK_g45 T n (by omega) h4 (by omega), decK_g45 16 n (by omega) (by omega) (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]; omega

/-- Stretch `j` (steps `200 j` to `200 (j + 1)`) meets only K guards numbered at most 6. -/
def chunkOK (j : Nat) : Bool :=
  match guardsTo 200 (ck j) (ck (j + 1)) with
  | some L => L.all fun e => decide (e.2 ≤ 6)
  | none => false

theorem chunk_T {T j : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (h : chunkOK j = true) :
    cstepN Sol.Tc.Gemm.body iex (decS T) 200 (ck j) = some (ck (j + 1)) := by
  unfold chunkOK at h
  split at h
  · rename_i L hL
    obtain ⟨hg, hs⟩ := guardsTo_sound hL
    rw [cstepN_decS hg (fun e he => kAgree_le h9 h4 e (by
      have := List.all_eq_true.mp h e he; simpa using this)), hs]
  · cases h

theorem prefix_T {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    ∀ J, (∀ j < J, chunkOK j = true) → cstepN Sol.Tc.Gemm.body iex (decS T) (200 * J) (ck 0) = some (ck J)
  | 0, _ => rfl
  | J + 1, h => by
    rw [show 200 * (J + 1) = 200 * J + 200 by ring, cstepN_add,
      prefix_T h9 h4 J (fun j hj => h j (by omega))]
    exact chunk_T h9 h4 (h J (by omega))

end Sol.TcAnyS.K
