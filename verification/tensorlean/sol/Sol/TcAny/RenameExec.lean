import Sol.TcAny.RenameStep

/-! # The statement executor's instruction case under renaming

Registers and the exit flag of `pureExecStmtD` on one instruction commute with a warp renaming that
also fixes the values the executor writes itself (a shuffle's and a shared load's, at places 0 and 2)
and the terms its settings record. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.StmtCert

variable {ρ : Var → Var}

theorem gInstrGuardTermPure_rn (hL : LoopRn ρ) (pr : PureRegs) (gi : GInstr) :
    gInstrGuardTermPure (rnR ρ pr) gi = rn ρ (gInstrGuardTermPure pr gi) := by
  unfold gInstrGuardTermPure
  split
  · rfl
  · exact guard_rn hL.inj hL.initReg pr _

theorem stepGuardedPure_rn (hL : LoopRn ρ) (g : SymTerm) (a b : PureRegs) (dsts : List (Ty × Nat)) :
    stepGuardedPure (rn ρ g) (rnR ρ a) (rnR ρ b) dsts = rnR ρ (stepGuardedPure g a b dsts) := by
  unfold stepGuardedPure
  have hf : ∀ (l : List (Ty × Nat)) (r0 : PureRegs),
      l.foldl (fun (r : PureRegs) (p : Ty × Nat) =>
        r.set p.1 p.2 (mkSelpPure (rn ρ g) ((rnR ρ b).get p.1 p.2) ((rnR ρ a).get p.1 p.2))) (rnR ρ r0) =
      rnR ρ (l.foldl (fun (r : PureRegs) (p : Ty × Nat) =>
        r.set p.1 p.2 (mkSelpPure g (b.get p.1 p.2) (a.get p.1 p.2))) r0) := by
    intro l
    induction l with
    | nil => intro r0; rfl
    | cons x l ih =>
      intro r0
      rw [List.foldl_cons, List.foldl_cons, get_rn hL.initReg, get_rn hL.initReg, ← mkSelpPure_rn hL.inj, ← set_rn]
      exact ih _
  split
  · rename_i h
    rw [rn_eq_const] at h
    subst h; rfl
  · split
    · simp_all [rn_eq_const]
    · exact hf _ _

theorem symTermEq_rn_fixed (hL : LoopRn ρ) {A : SymTerm} (hA : rn ρ A = A) (x : SymTerm) :
    symTermEq (rn ρ x) A = symTermEq x A := by
  conv_lhs => rw [← hA]
  simp only [symTermEq_eq_beq, beq_rn hL.inj]

/-- The executor settings' recorded terms are fixed by the renaming. -/
def CfgFixed (ρ : Var → Var) (D : ExecCfg) : Prop :=
  (∀ site T, D.shfls.lookup site = some T → rn ρ T = T) ∧
  (∀ site A, D.ldsh.lookup site = some A → rn ρ A = A) ∧
  (∀ site A V, D.stsh.lookup site = some (A, V) → rn ρ A = A ∧ rn ρ V = V)

/-- The values the executor writes itself are fixed by the renaming. -/
def OwnFixed (ρ : Var → Var) : Prop := ∀ s, ρ (.warpValue s 0 0) = .warpValue s 0 0 ∧ ρ (.warpValue s 2 0) = .warpValue s 2 0

theorem shCase_rn (hL : LoopRn ρ) {D : ExecCfg} (hD : CfgFixed ρ D) (hW : OwnFixed ρ) {defV : Var → Bool}
    (hdV : ∀ v, defV (ρ v) = defV v) (pr : PureRegs) (gi : GInstr) :
    shCase D defV (rnR ρ pr) gi = (shCase D defV pr gi).map (fun r => { r with regs := rnR ρ r.regs }) := by
  unfold shCase
  split
  · rename_i d a hg hi
    split
    · rename_i A hA
      have hAf := hD.2.1 _ _ hA
      simp only [addr_rn hL.inj hL.initReg, isTotalInt_rn hdV, symTermEq_rn_fixed hL hAf]
      split_ifs <;> simp [set_rn, (hW gi.site).2]
    · rfl
  · split
    · rename_i A V hA
      obtain ⟨hAf, hVf⟩ := hD.2.2 _ _ _ hA
      simp only [addr_rn hL.inj hL.initReg, opnd_rn hL.inj hL.initReg, isTotalInt_rn hdV,
        symTermEq_rn_fixed hL hAf, symTermEq_rn_fixed hL hVf]
      split_ifs <;> rfl
    · rfl
  · rfl
  · rfl

/-- Registers and exit flag of a result. -/
def regsX (r : PureExecResult) : PureRegs × Bool := (r.regs, r.mayExit)

theorem pureExecStmtD_instr_rn (hL : LoopRn ρ) {D : ExecCfg} (hD : CfgFixed ρ D) (hW : OwnFixed ρ)
    (block : Dim3) (ps : List ParamSpec) (pr : PureRegs) (gi : GInstr) :
    (pureExecStmtD D block ps (rnR ρ pr) (.instr gi)).map regsX =
      (pureExecStmtD D block ps pr (.instr gi)).map (fun r => (rnR ρ r.regs, r.mayExit)) := by
  have hdV : ∀ v, paramSpecIntVar ps (ρ v) = paramSpecIntVar ps v := hL.cls (by intros; rfl)
  have hI := hL.initReg
  simp only [pureExecStmtD, shCase_rn hL hD hW hdV, gInstrGuardTermPure_rn hL]
  cases hsh : shCase D (paramSpecIntVar ps) pr gi with
  | some r => simp [regsX]
  | none =>
    simp only [Option.map_none, pureStepInstr_rn hL]
    generalize gi.instr = i
    generalize gInstrGuardTermPure pr gi = gt
    have hT := isTotalPred_rn hdV gt
    cases i <;> (try cases ‹Space›) <;>
      simp only [hT, addr_rn hL.inj hI, opnd_rn hL.inj hI, isTotalInt_rn hdV] <;> (try split_ifs) <;> (try rfl)
    all_goals (try (generalize pureStepInstr block ps pr _ D.packD = o; rcases o with _ | ⟨prS, rs⟩ <;> simp only [Option.map_none, Option.map_some, List.isEmpty_map] <;> (try split_ifs) <;> simp [regsX, stepGuardedPure_rn hL]; done))
    all_goals (try (split <;> simp [regsX]; done))
    case shfl mode d p a b c mask =>
      cases p with
      | some q => rfl
      | none =>
        simp only
        split
        · rename_i T hT0
          rw [symTermEq_rn_fixed hL (hD.1 _ _ hT0)]
          split_ifs <;> simp [regsX, set_rn, (hW _).1]
        · rfl

end Sol.TcAny
