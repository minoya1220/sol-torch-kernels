import Sol.TcAnyM.FinalM

/-! # One executor for the whole run

The T-tile run uses the extended tables with its own store table from the start: before the drain
there is no shared result store, so that executor steps as the others do there. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

/-- A steady-trip check never passes a shared result store. -/
theorem instrOKM_notStw {a : PureRegs} {gi : GInstr} (h : instrOKM a gi = true) : notStw gi = true := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  cases i <;> simp only [notStw]
  cases ‹Space› <;> simp only
  all_goals
    simp only [instrOKM, posOKM, ordOKM, locKindB, accOKM, incOKM, setpOKM, mulWOKM,
      addrOKM, tcResOKM, cpaOKM, Sol.TcAnyS.noRegOK, Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind,
      Sol.TcAnyS.barOK, accStepOK, accStepROK, ktIncOK, kt45OK, kt43OK, Sol.Tc.SymTc.isTcI,
      Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_true, Bool.true_and] at h
  all_goals simp at h

/-- The executor at a state depends only on the head instruction. -/
theorem ctstep_mono_at {B : Stmt} {e₁ e₂ : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool}
    {c : CSt} (hi : ∀ f k gi, c.fr = f :: k → f.dec B = some (.instr gi) → ∀ r, e₁ c.regs gi = some r →
      e₂ c.regs gi = some r) {x : CSt × PureExecResult} (h : ctstep B e₁ d c = some x) :
    ctstep B e₂ d c = some x := by
  have hc : ∀ f k gi, c.fr = f :: k → f.dec B = some (.instr gi) → ctinstr e₁ c gi k = some x →
      ctinstr e₂ c gi k = some x := by
    intro f k gi hfr hd h'
    unfold ctinstr at h' ⊢
    cases hr : e₁ c.regs gi with
    | none => rw [hr] at h'; cases h'
    | some r => rw [hr] at h'; rw [hi _ _ _ hfr hd _ hr]; exact h'
  unfold ctstep at h ⊢
  split at h
  · cases h
  · rename_i hex
    rw [if_neg hex]
    split at h
    · cases h
    · split at h
      all_goals first
        | exact h
        | (split at h
           · cases h
           · exact hc _ _ _ ‹_› ‹_› h)

/-- The decision at a state matters only at its head guard (any executor). -/
theorem ctstep_dec_at {e : PureRegs → GInstr → Option PureExecResult} {d₁ d₂ : SymTerm → Option Bool} {c : CSt}
    (h : ∀ g, headGuard c = some g → d₁ g = d₂ g) :
    ctstep Sol.Tc.Gemm.body e d₁ c = ctstep Sol.Tc.Gemm.body e d₂ c := by
  unfold ctstep
  split
  · rfl
  · rename_i hex
    split
    · rfl
    · rename_i f k hfr
      have hg : ∀ g s₁ s₂, f.dec Sol.Tc.Gemm.body = some (.ite g s₁ s₂) → d₁ (c.regs.guard g) = d₂ (c.regs.guard g) := by
        intro g s₁ s₂ he
        apply h
        simp only [headGuard, hfr, he]
      split
      · rfl
      · rfl
      · rfl
      · rename_i p g s₁ s₂ he
        rw [hg g s₁ s₂ he]
      · rename_i p g s₁ s₂ he
        rw [hg g s₁ s₂ he]
      · rfl
      · rfl
      · rfl

/-! ## The first 4134 steps -/

/-- A guard every tile count from 9 decides alike: decided without the count, or an early K guard. -/
def guardSafeB (g : SymTerm) : Bool :=
  (decAllG g).isSome || match K.kGuard g with
    | some (true, k) => decide (k ≤ 6)
    | some (false, c) => decide (1 ≤ c) && decide (c ≤ 6)
    | none => false

theorem guardSafe_sound {T : Nat} {g : SymTerm} (h : guardSafeB g = true) (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    decS T g = decS 16 g := by
  simp only [guardSafeB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact decS_of_all h
  · split at h
    · rename_i k hk
      rw [K.kGuard_sound hk]
      simp only [K.kTerm]
      simp only [decide_eq_true_eq] at h
      rw [decS_g45 (by omega) h4 (by omega), decS_g45 (by omega) (by omega) (by omega)]
      simp only [Option.some.injEq, decide_eq_decide]; omega
    · rename_i c hc
      rw [K.kGuard_sound hc]
      simp only [K.kTerm]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [decS_g43 (by omega) h4 h.1 (by omega), decS_g43 (by omega) (by omega) h.1 (by omega)]
      simp only [Option.some.injEq, decide_eq_decide]; omega
    · cases h

/-- The check at one state of the run's start. -/
def preStepB (c : CSt) : Bool :=
  !c.exited && match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => notStw gi
    | some (.ite g _ _) => guardSafeB (c.regs.guard g)
    | _ => true
  | [] => true

/-- `n` checked steps (literal tables, 16 tiles) from `a` reach `b`. -/
def preW : Nat → CSt → CSt → Bool
  | 0, a, b => cstEq a b
  | n + 1, a, b => preStepB a && match ctstep Sol.Tc.Gemm.body iex (decS 16) a with
    | some (a', _) => preW n a' b
    | none => false

theorem preW_append {n k : Nat} {a b c : CSt} (h1 : preW n a b = true) (h2 : preW k b c = true) :
    preW (n + k) a c = true := by
  induction n generalizing a with
  | zero => simp only [preW] at h1; rw [cstEq_eq h1, Nat.zero_add]; exact h2
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [preW, Bool.and_eq_true] at h1 ⊢
    obtain ⟨h0, h1⟩ := h1
    refine ⟨h0, ?_⟩
    split at h1
    · exact ih h1
    · cases h1

theorem preW_sound {T : Nat} (s : List (Nat × SymTerm × SymTerm)) (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    ∀ {n : Nat} {a b : CSt}, preW n a b = true →
      cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) n a = some b
  | 0, a, b, h => by simp only [preW] at h; rw [cstEq_eq h]; rfl
  | n + 1, a, b, h => by
    simp only [preW, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      have hst1 : ctstep Sol.Tc.Gemm.body (iexC (TLy M s)) (decS 16) a = some (a', r) := by
        refine ctstep_mono_at (fun f k gi hfr hd r' hr => ?_) hst
        have hn : notStw gi = true := by
          simp only [preStepB, Bool.and_eq_true, hfr, hd] at h0; exact h0.2
        rw [iexC_TLy hn]; exact iex_le_iexX M hr
      have hst2 : ctstep Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) a = some (a', r) := by
        rw [ctstep_dec_at (d₂ := decS 16)]
        · exact hst1
        · intro g hg
          unfold headGuard at hg
          simp only [preStepB, Bool.and_eq_true] at h0
          split at hg
          · rename_i f k hfr
            rw [hfr] at h0
            split at hg
            · rename_i g' s₁ s₂ he
              simp only [he, Option.some.injEq] at hg h0
              subst hg
              exact guardSafe_sound h0.2 h9 h4
            · cases hg
          · cases hg
      simp only [cstepN, hst2]
      exact preW_sound s h9 h4 h
    · cases h

end Sol.TcAnyM
