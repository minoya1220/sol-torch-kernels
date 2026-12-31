import Sol.Tc.CodedTrace

/-! # Simulation of the coded trace

The trace layer of the trip lemma. A relation `R` on register files that one instruction of the
executor keeps, and on which the decision procedure agrees for every guard, is kept by any number of
trace steps, with the same frames. The renaming of the loop's values and the shift of its counters and
offsets are two such relations; what is left for each is the per-instruction property. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}

/-- Two coded states related by `R`: same frames, same exit flag, registers related. -/
def CRel (R : PureRegs → PureRegs → Prop) (a b : CSt) : Prop :=
  a.fr = b.fr ∧ a.exited = b.exited ∧ R a.regs b.regs

/-- What the trace needs of one instruction: if `iexec` runs on the left, it runs on the right with
related registers and the same exit flag. -/
def IexSim (R : PureRegs → PureRegs → Prop) (iexec : PureRegs → GInstr → Option PureExecResult) : Prop :=
  ∀ a b gi r, R a b → iexec a gi = some r →
    ∃ r', iexec b gi = some r' ∧ R r.regs r'.regs ∧ r.mayExit = r'.mayExit

/-- What the trace needs of the decisions: related registers decide each guard alike. -/
def DecSim (R : PureRegs → PureRegs → Prop) (dec : SymTerm → Option Bool) : Prop :=
  ∀ a b g, R a b → dec (a.guard g) = dec (b.guard g)

theorem ctinstr_sim {R : PureRegs → PureRegs → Prop} (hI : IexSim R iexec) {fa fb k : List Frame}
    {ra0 rb0 : PureRegs} {ea eb : Bool} {gi : GInstr} (hr : R ra0 rb0) {a' : CSt} {ra : PureExecResult}
    (ha : ctinstr iexec ⟨fa, ra0, ea⟩ gi k = some (a', ra)) :
    ∃ b' rb, ctinstr iexec ⟨fb, rb0, eb⟩ gi k = some (b', rb) ∧ CRel R a' b' := by
  unfold ctinstr at ha ⊢
  simp only at ha ⊢
  split at ha
  · simp at ha
  · rename_i r hr1
    obtain ⟨r', hr', hrr, hx⟩ := hI _ _ gi r hr hr1
    simp only [hr', ← hx]
    split_ifs at ha ⊢ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hrr⟩)

theorem ctstep_sim {R : PureRegs → PureRegs → Prop} (hI : IexSim R iexec) (hD : DecSim R dec)
    {a b : CSt} (h : CRel R a b) {a' : CSt} {ra : PureExecResult}
    (ha : ctstep B iexec dec a = some (a', ra)) :
    ∃ b' rb, ctstep B iexec dec b = some (b', rb) ∧ CRel R a' b' := by
  obtain ⟨fa, ra0, ea⟩ := a
  obtain ⟨fb, rb0, eb⟩ := b
  obtain ⟨hf, he, hr⟩ := h
  simp only at hf he hr
  subst hf he
  have hdg := fun g => hD _ _ g hr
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
      rw [← hdg]
      generalize dec (ra0.guard _) = d at ha ⊢
      rcases d with _ | _ | _ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
      all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hr⟩)
    case instr.sub | instr.test | instr.skip =>
      revert ha
      split <;> intro ha
      · simp at ha
      · exact ctinstr_sim hI hr ha

theorem cstepN_sim {R : PureRegs → PureRegs → Prop} (hI : IexSim R iexec) (hD : DecSim R dec) :
    ∀ (n : Nat) {a b : CSt} {a' : CSt}, CRel R a b → cstepN B iexec dec n a = some a' →
      ∃ b', cstepN B iexec dec n b = some b' ∧ CRel R a' b'
  | 0, a, b, a', h, ha => by
    simp only [cstepN, Option.some.injEq] at ha; subst ha; exact ⟨b, rfl, h⟩
  | n + 1, a, b, a', h, ha => by
    simp only [cstepN] at ha ⊢
    split at ha
    · rename_i c ra hc
      obtain ⟨b1, rb, hb1, h1⟩ := ctstep_sim hI hD h hc
      simp only [hb1]
      exact cstepN_sim hI hD n h1 ha
    · simp at ha

/-! ## Only the body's instructions and guards -/

/-- `gi` is an instruction of the body `B`. -/
def InstrIn (B : Stmt) (gi : GInstr) : Prop := ∃ p, subAt B p = some (.instr gi)

/-- `g` is a guard the trace of `B` decides: an `if`'s, or a loop's condition. -/
def GuardIn (B : Stmt) (g : Guard) : Prop :=
  (∃ p s₁ s₂, subAt B p = some (.ite g s₁ s₂)) ∨ ∃ p b, subAt B p = some (.doWhile b g)

/-- `IexSim` for the body's instructions only. -/
def IexSimB (R : PureRegs → PureRegs → Prop) (iexec : PureRegs → GInstr → Option PureExecResult) (B : Stmt) :
    Prop :=
  ∀ a b gi r, InstrIn B gi → R a b → iexec a gi = some r →
    ∃ r', iexec b gi = some r' ∧ R r.regs r'.regs ∧ r.mayExit = r'.mayExit

/-- `DecSim` for the body's guards only. -/
def DecSimB (R : PureRegs → PureRegs → Prop) (dec : SymTerm → Option Bool) (B : Stmt) : Prop :=
  ∀ a b g, GuardIn B g → R a b → dec (a.guard g) = dec (b.guard g)

theorem frame_dec_instr {f : Frame} {gi : GInstr} (h : f.dec B = some (.instr gi)) : InstrIn B gi := by
  cases f with
  | sub p => exact ⟨p, h⟩
  | test p =>
    simp only [Frame.dec] at h
    split at h <;> simp at h
  | skip => simp [Frame.dec] at h

theorem frame_dec_ite {f : Frame} {g : Guard} {s₁ s₂ : Stmt} (h : f.dec B = some (.ite g s₁ s₂)) :
    GuardIn B g := by
  cases f with
  | sub p => exact Or.inl ⟨p, s₁, s₂, h⟩
  | test p =>
    simp only [Frame.dec] at h
    split at h
    · rename_i b c hc
      simp only [Option.some.injEq, Stmt.ite.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact Or.inr ⟨p, b, hc⟩
    · simp at h
  | skip => simp [Frame.dec] at h

theorem ctinstr_simB {R : PureRegs → PureRegs → Prop} (hI : IexSimB R iexec B) {fa fb k : List Frame}
    {ra0 rb0 : PureRegs} {ea eb : Bool} {gi : GInstr} (hin : InstrIn B gi) (hr : R ra0 rb0) {a' : CSt}
    {ra : PureExecResult} (ha : ctinstr iexec ⟨fa, ra0, ea⟩ gi k = some (a', ra)) :
    ∃ b' rb, ctinstr iexec ⟨fb, rb0, eb⟩ gi k = some (b', rb) ∧ CRel R a' b' := by
  unfold ctinstr at ha ⊢
  simp only at ha ⊢
  split at ha
  · simp at ha
  · rename_i r hr1
    obtain ⟨r', hr', hrr, hx⟩ := hI _ _ gi r hin hr hr1
    simp only [hr', ← hx]
    split_ifs at ha ⊢ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hrr⟩)

theorem ctstep_simB {R : PureRegs → PureRegs → Prop} (hI : IexSimB R iexec B) (hD : DecSimB R dec B)
    {a b : CSt} (h : CRel R a b) {a' : CSt} {ra : PureExecResult}
    (ha : ctstep B iexec dec a = some (a', ra)) :
    ∃ b' rb, ctstep B iexec dec b = some (b', rb) ∧ CRel R a' b' := by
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
      rw [← hD _ _ _ (frame_dec_ite hfd) hr]
      generalize dec (ra0.guard _) = d at ha ⊢
      rcases d with _ | _ | _ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
      all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hr⟩)
    case instr.sub | instr.test | instr.skip =>
      revert ha
      split <;> intro ha
      · simp at ha
      · exact ctinstr_simB hI (frame_dec_instr hfd) hr ha

theorem cstepN_simB {R : PureRegs → PureRegs → Prop} (hI : IexSimB R iexec B) (hD : DecSimB R dec B) :
    ∀ (n : Nat) {a b : CSt} {a' : CSt}, CRel R a b → cstepN B iexec dec n a = some a' →
      ∃ b', cstepN B iexec dec n b = some b' ∧ CRel R a' b'
  | 0, a, b, a', h, ha => by
    simp only [cstepN, Option.some.injEq] at ha; subst ha; exact ⟨b, rfl, h⟩
  | n + 1, a, b, a', h, ha => by
    simp only [cstepN] at ha ⊢
    split at ha
    · rename_i c ra hc
      obtain ⟨b1, rb, hb1, h1⟩ := ctstep_simB hI hD h hc
      simp only [hb1]
      exact cstepN_simB hI hD n h1 ha
    · simp at ha

/-! ## Inside a window

The obligations only where the run is: `W` a set of states of the left run (the trip's positions, and
what holds of its registers there, such as a counter's range), each instruction and guard asked about
only at a state in `W`, and the left run assumed to stay in `W`. -/

/-- `IexSim` at the stacks of `W`. -/
def IexSimW (R : PureRegs → PureRegs → Prop) (iexec : PureRegs → GInstr → Option PureExecResult) (B : Stmt)
    (W : CSt → Prop) : Prop :=
  ∀ f k a b gi r, W ⟨f :: k, a, false⟩ → f.dec B = some (.instr gi) → R a b → iexec a gi = some r →
    ∃ r', iexec b gi = some r' ∧ R r.regs r'.regs ∧ r.mayExit = r'.mayExit

/-- `DecSim` at the stacks of `W`. -/
def DecSimW (R : PureRegs → PureRegs → Prop) (dec : SymTerm → Option Bool) (B : Stmt)
    (W : CSt → Prop) : Prop :=
  ∀ f k a b g s₁ s₂, W ⟨f :: k, a, false⟩ → f.dec B = some (.ite g s₁ s₂) → R a b → dec (a.guard g) = dec (b.guard g)

theorem ctinstr_simG {R : PureRegs → PureRegs → Prop} {fa fb k : List Frame} {ra0 rb0 : PureRegs}
    {ea eb : Bool} {gi : GInstr}
    (hgi : ∀ r, iexec ra0 gi = some r → ∃ r', iexec rb0 gi = some r' ∧ R r.regs r'.regs ∧ r.mayExit = r'.mayExit)
    {a' : CSt} {ra : PureExecResult} (ha : ctinstr iexec ⟨fa, ra0, ea⟩ gi k = some (a', ra)) :
    ∃ b' rb, ctinstr iexec ⟨fb, rb0, eb⟩ gi k = some (b', rb) ∧ CRel R a' b' := by
  unfold ctinstr at ha ⊢
  simp only at ha ⊢
  split at ha
  · simp at ha
  · rename_i r hr1
    obtain ⟨r', hr', hrr, hx⟩ := hgi r hr1
    simp only [hr', ← hx]
    split_ifs at ha ⊢ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hrr⟩)

theorem ctstep_simW {R : PureRegs → PureRegs → Prop} {W : CSt → Prop} (hI : IexSimW R iexec B W)
    (hD : DecSimW R dec B W) {a b : CSt} (hW : W a) (h : CRel R a b) {a' : CSt} {ra : PureExecResult}
    (ha : ctstep B iexec dec a = some (a', ra)) :
    ∃ b' rb, ctstep B iexec dec b = some (b', rb) ∧ CRel R a' b' := by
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
      generalize dec (ra0.guard _) = d at ha ⊢
      rcases d with _ | _ | _ <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
      all_goals (obtain ⟨rfl, -⟩ := ha; exact ⟨_, _, rfl, rfl, rfl, hr⟩)
    case instr.sub | instr.test | instr.skip =>
      revert ha
      split <;> intro ha
      · simp at ha
      · exact ctinstr_simG (fun r hr1 => hI _ _ _ _ _ r hW hfd hr hr1) ha

theorem cstepN_simW {R : PureRegs → PureRegs → Prop} {W : CSt → Prop} (hI : IexSimW R iexec B W)
    (hD : DecSimW R dec B W) :
    ∀ (n : Nat) {a b : CSt} {a' : CSt},
      (∀ m < n, ∀ c, cstepN B iexec dec m a = some c → W c) →
      CRel R a b → cstepN B iexec dec n a = some a' →
      ∃ b', cstepN B iexec dec n b = some b' ∧ CRel R a' b'
  | 0, a, b, a', _, h, ha => by
    simp only [cstepN, Option.some.injEq] at ha; subst ha; exact ⟨b, rfl, h⟩
  | n + 1, a, b, a', hT, h, ha => by
    simp only [cstepN] at ha ⊢
    split at ha
    · rename_i c ra hc
      have hW0 : W a := hT 0 (by omega) a rfl
      obtain ⟨b1, rb, hb1, h1⟩ := ctstep_simW hI hD hW0 h hc
      simp only [hb1]
      refine cstepN_simW hI hD n ?_ h1 ha
      intro m hm c' hc'
      apply hT (m + 1) (by omega) c'
      simp only [cstepN, hc]
      exact hc'
    · simp at ha

end Sol.TcAny
