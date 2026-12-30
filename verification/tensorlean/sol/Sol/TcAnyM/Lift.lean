import Sol.TcAnyM.ShiftStep
import Sol.TcAnyS.TabX

/-! # From the stepper to the K = 512 trace executor

An unguarded instruction of the loop's ordinary kinds runs in the trace executor as the stepper
followed by the register rewrite. So a stepper lemma that keeps the three-trip relation gives the
executor obligation of the trace simulation at that instruction. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
variable {m M : Nat}
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.TcKS.GemmRunG

/-- The ordinary kinds, outside the special cases the executors take first. -/
theorem iex_ordinary {gi : GInstr} (hg : gi.guard = none) (hk : LocKind gi.instr) (pr : PureRegs) :
    iexX M pr gi = (pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps pr gi.instr DL.packD).map fun x =>
      { regs := Sol.mapRegs rmG x.1, writes := [], reads := guardReadsPure (.const 1) x.2, stvBases := [],
        iteGuards := [], mayExit := false } := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg; subst hg
  unfold iexX Sol.Tc.SymTc.pathExecT
  simp only at hk ⊢
  cases i <;> simp only [LocKind] at hk
  all_goals simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Sol.Tc.SymTc.isTcI, Bool.false_eq_true, Bool.and_false,
    Option.isNone_none, Bool.true_and, if_false, pureExecStmtD, shCase, gInstrGuardTermPure]
  all_goals
    cases pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps pr _ DL.packD with
    | none => rfl
    | some x => simp [isTotalPred, stepGuardedPure]

/-- A stepper lemma keeping `TripRel` gives the executor obligation at that instruction. -/
theorem iex_sim_ordinary {gi : GInstr} (hg : gi.guard = none) (hk : LocKind gi.instr) {a b : PureRegs}
    (hstep : ∀ a' rs, pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps a gi.instr DL.packD = some (a', rs) →
      ∃ b' rs', pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps b gi.instr DL.packD = some (b', rs') ∧
        TripRel m a' b')
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  rw [iex_ordinary hg hk] at ha ⊢
  cases hs : pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps a gi.instr DL.packD with
  | none => rw [hs] at ha; cases ha
  | some x =>
    rw [hs] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    obtain ⟨b', rs', hb, hr⟩ := hstep x.1 x.2 hs
    rw [hb]
    exact ⟨_, rfl, tripRel_mapRegs hr, rfl⟩

/-- The epilogue's local kinds (as the ordinary ones), outside the special cases the executors take first. -/
theorem iex_ordinary2 {gi : GInstr} (hg : gi.guard = none) (hk : LocKind2 gi.instr) (pr : PureRegs) :
    iexX M pr gi = (pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps pr gi.instr DL.packD).map fun x =>
      { regs := Sol.mapRegs rmG x.1, writes := [], reads := guardReadsPure (.const 1) x.2, stvBases := [],
        iteGuards := [], mayExit := false } := by
  obtain ⟨g, i, site, order, strong, sc⟩ := gi
  simp only at hg; subst hg
  unfold iexX Sol.Tc.SymTc.pathExecT
  simp only at hk ⊢
  cases i <;> simp only [LocKind2] at hk
  all_goals simp only [Sol.Tc.SymTc.isNoRegI, Sol.Tc.SymTc.noRegKind, Sol.Tc.SymTc.isShvI, Sol.Tc.SymTc.isTcI, Bool.false_eq_true, Bool.and_false,
    Option.isNone_none, Bool.true_and, if_false, pureExecStmtD, shCase, gInstrGuardTermPure]
  all_goals
    cases pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps pr _ DL.packD with
    | none => rfl
    | some x => simp [isTotalPred, stepGuardedPure]

/-- For the epilogue's local kinds: a stepper lemma keeping `TripRel` gives the executor obligation at that instruction. -/
theorem iex_sim_ordinary2 {gi : GInstr} (hg : gi.guard = none) (hk : LocKind2 gi.instr) {a b : PureRegs}
    (hstep : ∀ a' rs, pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps a gi.instr DL.packD = some (a', rs) →
      ∃ b' rs', pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps b gi.instr DL.packD = some (b', rs') ∧
        TripRel m a' b')
    {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  rw [iex_ordinary2 hg hk] at ha ⊢
  cases hs : pureStepInstr Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps a gi.instr DL.packD with
  | none => rw [hs] at ha; cases ha
  | some x =>
    rw [hs] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    obtain ⟨b', rs', hb, hr⟩ := hstep x.1 x.2 hs
    rw [hb]
    exact ⟨_, rfl, tripRel_mapRegs hr, rfl⟩

end Sol.TcAnyM
