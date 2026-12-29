import Sol.TcAnyS.KtStep

/-! # Checking a run of the symbolic-K trace position by position, K-term registers included

`walkOK n a b`: `n` steps from `a` reach `b`, and at each state on the way the next instruction passes
`posOK` and the next guard passes `guardOK`. Its soundness gives the window of the trace simulation. -/

namespace Sol.TcAnyS.K
open Sol.TcAny Sol.TcAnyS
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The check at one state. -/
def stepOKAt (c : CSt) : Bool :=
  !c.exited && match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => posOK c.regs gi || binOK c.regs gi
    | some (.ite g _ _) => guardOK c.regs g || ktGuardOK c.regs g
    | _ => true
  | [] => true

/-- `n` checked steps from `a` reach `b`. -/
def walkOK : Nat → CSt → CSt → Bool
  | 0, a, b => cstEq a b
  | n + 1, a, b => stepOKAt a && match ctstep Sol.Tc.Gemm.body iex (decK 16) a with
    | some (a', _) => walkOK n a' b
    | none => false

theorem walkOK_sound : ∀ {n : Nat} {a b : CSt}, walkOK n a b = true →
    cstepN Sol.Tc.Gemm.body iex (decK 16) n a = some b ∧
      ∀ m < n, ∀ c, cstepN Sol.Tc.Gemm.body iex (decK 16) m a = some c → stepOKAt c = true
  | 0, a, b, h => by
    simp only [walkOK] at h
    exact ⟨by rw [cstEq_eq h]; rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | n + 1, a, b, h => by
    simp only [walkOK, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      obtain ⟨hN, hW⟩ := walkOK_sound h
      refine ⟨by simp [cstepN, hst, hN], ?_⟩
      intro m hm c hc
      cases m with
      | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
      | succ m =>
        simp only [cstepN, hst] at hc
        exact hW m (by omega) c hc
    · cases h

theorem walkOK_append {n m : Nat} {a b c : CSt} (h1 : walkOK n a b = true) (h2 : walkOK m b c = true) :
    walkOK (n + m) a c = true := by
  induction n generalizing a with
  | zero => simp only [walkOK] at h1; rw [cstEq_eq h1, Nat.zero_add]; exact h2
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [walkOK, Bool.and_eq_true] at h1 ⊢
    obtain ⟨h0, h1⟩ := h1
    refine ⟨h0, ?_⟩
    split at h1
    · exact ih h1
    · cases h1

/-- The window: states that pass the check. -/
def Wok (c : CSt) : Prop := stepOKAt c = true

theorem iexSimW_ok : IexSimW TripRel iex Sol.Tc.Gemm.body Wok := by
  intro f k a b gi r hW hf hR ha
  simp only [Wok, stepOKAt, Bool.not_false, Bool.true_and, hf, Bool.or_eq_true] at hW
  rcases hW with hW | hW
  · exact posOK_sound hW hR ha
  · exact binOK_sound hW hR ha

theorem decSimW_ok : DecSimW TripRel (decK 16) Sol.Tc.Gemm.body Wok := by
  intro f k a b g s₁ s₂ hW hf hR
  simp only [Wok, stepOKAt, Bool.not_false, Bool.true_and, hf, Bool.or_eq_true] at hW
  rcases hW with hW | hW
  · exact guardOK_sound hW hR
  · exact ktGuardOK_sound hW hR

/-- The trip lemma from a checked run: if `n` checked steps take `a` to `a'` and `b` is related to `a`,
then `n` steps from `b` reach a state related to `a'`. -/
theorem trip_of_walk {n : Nat} {a a' b : CSt} (hw : walkOK n a a' = true) (h : CRel TripRel a b) :
    ∃ b', cstepN Sol.Tc.Gemm.body iex (decK 16) n b = some b' ∧ CRel TripRel a' b' := by
  obtain ⟨hN, hW⟩ := walkOK_sound hw
  exact cstepN_simW iexSimW_ok decSimW_ok n hW h hN

end Sol.TcAnyS.K
