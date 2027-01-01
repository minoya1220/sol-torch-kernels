import Sol.Tc.GemmLaunchG

/-! # What a step records

A plain instruction and a shared-memory one record no global read, no store base and no guard (`pure_res`, `shCase_res`,
`shvCase_res`). -/

namespace Sol.Tc.GemmIexG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRunG
open Checks

variable [GK] [Checks]

theorem ite_pair_nil {α β : Type} {c : Prop} [Decidable c] {a b p : α} {rs : List β}
    (h : (if c then some (a, ([] : List β)) else some (b, [])) = some (p, rs)) : rs = [] := by
  split_ifs at h <;> simp_all

theorem pureStepInstr_nil {block : Dim3} {ps : List ParamSpec} {pr p' : PureRegs} {i : Instr} {D : Bool}
    {rs : List PtxSem.Symbolic.Reconstruct.StmtCert.SymGlobalRead} (h : pureStepInstr block ps pr i D = some (p', rs))
    (h1 : ∀ t w d a, i ≠ .ld .global t w d a) (h2 : ∀ t w ds a, i ≠ .ldv .global t w ds a) : rs = [] := by
  unfold pureStepInstr at h
  split at h
  all_goals first
    | exact absurd rfl (h1 _ _ _ _)
    | exact absurd rfl (h2 _ _ _ _)
    | skip
  all_goals (repeat' (first | split at h | split_ifs at h))
  all_goals first | exact ite_pair_nil h | simp_all

open Sol.Tc.Gemm (body flat)

theorem noGLdOK_ok : noGLdOK = true := by decide +kernel

theorem shvCase_res {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shvCase T defV pr gi = some r) : r.iteGuards = [] ∧ r.reads = [] ∧ r.stvBases = [] := by
  unfold shvCase at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldv sp t w ds a =>
    cases sp <;> cases w <;> simp only at h <;> try (cases h; done)
    rcases hA : T.ldv.lookup gi.site with _ | A <;> simp only [hA, bind, Option.bind] at h
    · cases h
    split_ifs at h; cases h; simp
  case st sp t w a v =>
    cases sp <;> simp only at h <;> try (cases h; done)
    rcases hA : T.stw.lookup gi.site with _ | ⟨A, V⟩ <;> simp only [hA, bind, Option.bind] at h
    · cases h
    split_ifs at h; cases h; simp

theorem shCase_res {D : ExecCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : shCase D defV pr gi = some r) : r.iteGuards = [] ∧ r.reads = [] ∧ r.stvBases = [] := by
  unfold shCase at h
  split at h
  · split at h
    · split_ifs at h; cases h; simp
    · cases h
  · split at h
    · split_ifs at h; cases h; simp
    · cases h
  · cases h; simp
  · cases h

theorem pure_res {D : ExecCfg} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : pureExecStmtD D block ps pr (.instr gi) = some r)
    (h1 : ∀ t w d a, gi.instr ≠ .ld .global t w d a) (h2 : ∀ t w ds a, gi.instr ≠ .ldv .global t w ds a) :
    r.iteGuards = [] ∧ ((r.reads = [] ∧ r.stvBases = []) ∨
      (∃ t w a vs, gi.instr = .stv .global t w a vs ∧ r.reads = [] ∧
        r.stvBases = [⟨pr.addr a, t.width, vs.length⟩])) := by
  simp only [pureExecStmtD] at h
  split at h
  · cases h; rename_i hs; obtain ⟨a, b, c⟩ := shCase_res hs; exact ⟨a, .inl ⟨b, c⟩⟩
  rename_i hsc
  split at h
  all_goals (repeat' (first | split at h | split_ifs at h))
  all_goals first
    | (cases h; done)
    | (cases h; simp; done)
    | (cases h; exact ⟨rfl, .inr ⟨_, _, _, _, by assumption, rfl, rfl⟩⟩)
    | (cases h
       have hps := ‹pureStepInstr _ _ _ _ _ = some _›
       have := pureStepInstr_nil hps (fun t w d a he => h1 t w d a he) (fun t w ds a he => h2 t w ds a he)
       subst this; simp [guardReadsPure])

end Sol.Tc.GemmIexG
