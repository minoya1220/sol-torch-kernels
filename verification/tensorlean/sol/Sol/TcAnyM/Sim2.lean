import Sol.TcAny.Sim

/-! # The windowed trace simulation with a decision on each side

As `cstepN_simW`, the left run under `dec₁` and the right under `dec₂`, the guards at the left run's
states deciding alike on the two sides. Used where the two sides are traces for different tile
counts. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult}

/-- `DecSimW` with a decision on each side. -/
def DecSimW2 (R : PureRegs → PureRegs → Prop) (dec₁ dec₂ : SymTerm → Option Bool) (B : Stmt)
    (W : CSt → Prop) : Prop :=
  ∀ f k a b g s₁ s₂, W ⟨f :: k, a, false⟩ → f.dec B = some (.ite g s₁ s₂) → R a b →
    dec₁ (a.guard g) = dec₂ (b.guard g)

theorem ctstep_simW2 {R : PureRegs → PureRegs → Prop} {W : CSt → Prop} {dec₁ dec₂ : SymTerm → Option Bool}
    (hI : IexSimW R iexec B W) (hD : DecSimW2 R dec₁ dec₂ B W) {a b : CSt} (hW : W a) (h : CRel R a b)
    {a' : CSt} {ra : PureExecResult} (ha : ctstep B iexec dec₁ a = some (a', ra)) :
    ∃ b' rb, ctstep B iexec dec₂ b = some (b', rb) ∧ CRel R a' b' := by
  obtain ⟨fa, ra0, ea⟩ := a
  obtain ⟨fb, rb0, eb⟩ := b
  obtain ⟨hf, he, hr⟩ := h
  simp only at hf he hr
  subst hf he
  unfold ctstep at ha ⊢
  cases ea
  case true => simp at ha
  simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
  cases fa with
  | nil => simp at ha
  | cons f k =>
    simp only at ha ⊢
    rcases hfd : f.dec B with _ | s
    · simp [hfd] at ha
    simp only [hfd] at ha ⊢
    cases s <;> cases f <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;> dsimp only
    all_goals try (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hr⟩)
    case ite.sub | ite.test =>
      rw [← hD _ _ _ _ _ _ _ hW hfd hr]
      generalize dec₁ (ra0.guard _) = d at ha ⊢
      rcases d with _ | _ | _ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
      all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hr⟩)
    case instr.sub | instr.test | instr.skip =>
      revert ha
      split <;> intro ha
      · simp at ha
      · exact ctinstr_simG (fun r hr1 => hI _ _ _ _ _ r hW hfd hr hr1) ha

theorem cstepN_simW2 {R : PureRegs → PureRegs → Prop} {W : CSt → Prop} {dec₁ dec₂ : SymTerm → Option Bool}
    (hI : IexSimW R iexec B W) (hD : DecSimW2 R dec₁ dec₂ B W) :
    ∀ (n : Nat) {a b : CSt} {a' : CSt},
      (∀ m < n, ∀ c, cstepN B iexec dec₁ m a = some c → W c) →
      CRel R a b → cstepN B iexec dec₁ n a = some a' →
      ∃ b', cstepN B iexec dec₂ n b = some b' ∧ CRel R a' b'
  | 0, a, b, a', _, h, ha => by
    simp only [cstepN, Option.some.injEq] at ha; subst ha; exact ⟨b, rfl, h⟩
  | n + 1, a, b, a', hT, h, ha => by
    simp only [cstepN] at ha ⊢
    split at ha
    · rename_i c ra hc
      have hW0 : W a := hT 0 (by omega) a rfl
      obtain ⟨b1, rb, hb1, h1⟩ := ctstep_simW2 hI hD hW0 h hc
      simp only [hb1]
      refine cstepN_simW2 hI hD n ?_ h1 ha
      intro m hm c' hc'
      apply hT (m + 1) (by omega) c'
      simp only [cstepN, hc]
      exact hc'
    · simp at ha

end Sol.TcAny
