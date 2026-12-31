import Sol.TcK192.GemmLaunchG

namespace Sol.TcK192.GemmIexG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcK192.GemmRunG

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

/-- The body loads nothing from global memory. -/
def noGLdOK : Bool := (flat body).all fun g => match g.instr with
  | .ld .global .. => false | .ldv .global .. => false | _ => true

theorem noGLdOK_ok : noGLdOK = true := by decide +kernel

theorem tcCase_res {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    (h : tcCase T defV pr gi = some r) :
    r.iteGuards = [] ∧ ((r.reads = [] ∧ r.stvBases = []) ∨
      ∃ m Dt St z, occOf T.K pr gi.site = some m ∧ (∃ d s n o, gi.instr = .cpAsync d s n (some o)) ∧
        T.cpa.lookup (gi.site, m) = some (Dt, St, z) ∧ r.reads = cpaReads St z ∧
        r.stvBases = [⟨St, .w16, z.toNat / 2⟩]) := by
  unfold tcCase at h
  rcases hg : gi.guard with _ | g
  swap
  · simp only [hg] at h; cases h
  rcases hi : gi.instr with _ | _ | _ <;> simp only [hg, hi] at h
  all_goals first | (cases h; done) | skip
  case ldmatrix tr ds a =>
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.ldm.lookup (gi.site, n) with _ | A <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; simp
  case mmaSync shape ty d a b c f =>
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.mma.lookup (gi.site, n) with _ | ⟨As, Bs, Cs⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h; simp
  case cpAsync dA sA size o =>
    rcases o with _ | o
    · simp at h
    simp only at h
    rcases hn : occOf T.K pr gi.site with _ | n <;> simp only [hn, bind, Option.bind] at h
    · cases h
    rcases hA : T.cpa.lookup (gi.site, n) with _ | ⟨Dt, St, z⟩ <;> simp only [hA] at h
    · cases h
    split_ifs at h; cases h
    exact ⟨rfl, .inr ⟨n, Dt, St, z, rfl, ⟨dA, sA, size, o, rfl⟩, hA, rfl, rfl⟩⟩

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

set_option maxRecDepth 100000 in
/-- What one instruction's step records: no branch guards; reads and source ranges only for a copy,
and a store range only for a global vector store. -/
theorem iex_shape {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iex pr gi = some r)
    (hm : gi ∈ flat body) :
    r.iteGuards = [] ∧
    ((r.reads = [] ∧ r.stvBases = []) ∨
     (∃ m Dt St z, occOf K pr gi.site = some m ∧ (∃ d s n o, gi.instr = .cpAsync d s n (some o)) ∧
        cpaL.lookup (gi.site, m) = some (Dt, St, z) ∧ r.reads = cpaReads St z ∧
        r.stvBases = [⟨St, .w16, z.toNat / 2⟩]) ∨
     (∃ t w a vs, gi.instr = .stv .global t w a vs ∧ r.reads = [] ∧
        r.stvBases = [⟨pr.addr a, t.width, vs.length⟩])) := by
  have hng := List.all_eq_true.mp noGLdOK_ok gi hm
  have hie' : pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi) = some r := hie
  simp only [pathExecT] at hie'
  split_ifs at hie' with h1 h2 h3
  · cases hie'; simp
  · obtain ⟨h1, h2, h3⟩ := shvCase_res hie'
    exact ⟨h1, .inl ⟨h2, h3⟩⟩
  · obtain ⟨hit, hcase⟩ := tcCase_res hie'
    refine ⟨hit, ?_⟩
    rcases hcase with h | ⟨m, Dt, St, z, hm, hc, hl, hr, hs⟩
    · exact .inl h
    · exact .inr (.inl ⟨m, Dt, St, z, hm, hc, hl, hr, hs⟩)
  · obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp hie'
    have hp := pure_res h0
      (fun t w d a he => by rw [he] at hng; simp at hng) (fun t w ds a he => by rw [he] at hng; simp at hng)
    obtain ⟨hi, hc⟩ := hp
    refine ⟨hi, ?_⟩
    rcases hc with h | h
    · exact .inl h
    · exact .inr (.inr h)

end Sol.TcK192.GemmIexG
