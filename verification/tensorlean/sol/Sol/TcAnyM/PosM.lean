import Sol.TcAnyM.FinalM

/-! # Every step of the T-tile run, from the recorded runs

The relation holds not only at the ends of the checked runs but at every step in between: the T-tile
run's state `j` steps into a steady stretch, or into the drain, has the frames, exit flag and related
registers of the recorded run's state `j` steps in. So what sits at each place of the T-tile trace is
known from the recorded runs. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

theorem cstepN_prefix {B : Stmt} {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool} :
    ∀ {n j : Nat} {a b : CSt}, j ≤ n → cstepN B e d n a = some b → ∃ c, cstepN B e d j a = some c
  | n, 0, a, b, _, _ => ⟨a, rfl⟩
  | 0, j + 1, a, b, hj, _ => absurd hj (by omega)
  | n + 1, j + 1, a, b, hj, h => by
    simp only [cstepN] at h ⊢
    split at h
    · rename_i c r hc
      exact cstepN_prefix (by omega) h
    · cases h

/-- Inside a checked drain: every step. -/
theorem drain_at {s : List (Nat × SymTerm × SymTerm)} {T0 n : Nat} (h9 : 9 ≤ T0) (h4 : T0 + 3 * m ≤ 1000)
    (hM : Mroom M) (hm : m ≤ Mmax) {a e b : CSt} (hw : walkDM s T0 n a e = true) (h : CRel (TripRel m) a b)
    {j : Nat} (hj : j ≤ n) {c : CSt} (hc : cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T0) j a = some c) :
    ∃ c', cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwExt m s))) (decS (T0 + 3 * m)) j b = some c' ∧
      CRel (TripRel m) c c' := by
  obtain ⟨-, hW⟩ := walkDM_sound (M := M) hw
  refine cstepN_simW3 (W := fun c => stepDM s T0 c = true) ?_ ?_ j (fun k hk c hc => hW k (by omega) c hc) h hc
  · intro f k a b gi r hWc hf hR ha
    simp only [stepDM, Bool.not_false, Bool.true_and, hf] at hWc
    exact instrDM_sound hWc hM hm (by omega) hR ha
  · intro f k a b g s₁ s₂ hWc hf hR
    simp only [stepDM, Bool.not_false, Bool.true_and, hf] at hWc
    exact guardDM_sound hWc hR h9 h4

/-- Inside a checked stretch of trips: every step. -/
theorem trips_at {T n : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (hM : Mroom M) (hm : m ≤ Mmax) (hT : 3 * m + 8 ≤ T)
    {a a' b : CSt} (hw : walkOKM n a a' = true) (h : CRel (TripRel m) a b) {j : Nat} (hj : j ≤ n) {c : CSt}
    (hc : cstepN Sol.Tc.Gemm.body (iexX M) (decS T) j a = some c) :
    ∃ c', cstepN Sol.Tc.Gemm.body (iexX M) (decS T) j b = some c' ∧ CRel (TripRel m) c c' := by
  obtain ⟨-, hW⟩ := walkOKM_sound (M := M) h9 h4 hw
  exact cstepN_simW (iexSimW_okM hM hm) (decSimW_okM hT h4) j (fun k hk c hc => hW k (by omega) c hc) h hc

end Sol.TcAnyM
