import Sol.Tc.PathExecT

/-! # The executor with zero-filled copies (`pathExecTS`)

`pathExecT` with one more `cp.async` case: a copy whose source size is `selp P 16 0`, listed in
`TcCfgS.cpaS` with its addresses and `P`. It reads its 16 bytes from global memory where `P` holds
(its reads carry `P` as their guard) and fills them with zeros where it does not, as a partial
GEMM tile's copies do. `pathExecTS_sound` is `pathExecT_sound` with that case. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.Summary

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `TcCfg` with the copies whose source size is `selp P 16 0`: their shared and global
addresses, and `P`. -/
structure TcCfgS extends TcCfg where
  cpaS : List ((Nat × Nat) × SymTerm × SymTerm × SymTerm) := []

def selpSz (P : SymTerm) : SymTerm := .app3 .selp P (.const 16) (.const 0)

/-- The eight 16-bit cells a `cp.async` of source size `selp P 16 0` reads where `P` holds. -/
def cpaReadsP (S P : SymTerm) : List SymGlobalRead :=
  (List.range 8).map fun j => ⟨P, vecCellTerm S ⟨.b, .w16⟩ j, .w16⟩

/-- The executor's case for a tensor-core instruction, `none` if anything is off. -/

def tcCaseS (T : TcCfgS) (defV : Var → Bool) (pr : PureRegs) (gi : GInstr) : Option PureExecResult :=
  match gi.guard, gi.instr with
  | none, .ldmatrix _ ds a => do
    let n ← occOf T.K pr gi.site
    let A ← T.ldm.lookup (gi.site, n)
    if isTotalInt defV (pr.addr a) && symTermEq (pr.addr a) A then
      some ⟨setTcP pr gi.site 4 n ds, [], [], [], [], false⟩ else none
  | none, .mmaSync _ _ d a b c _ => do
    let n ← occOf T.K pr gi.site
    let (As, Bs, Cs) ← T.mma.lookup (gi.site, n)
    if regsEq pr a As && regsEq pr b Bs && regsEq pr c Cs then
      some ⟨setTcP pr gi.site 6 n d, [], [], [], [], false⟩ else none
  | none, .cpAsync dA sA _ (some o) => do
    let n ← occOf T.K pr gi.site
    match T.cpa.lookup (gi.site, n) with
    | some (Dt, St, z) =>
      if isTotalInt defV (pr.addr dA) && symTermEq (pr.addr dA) Dt && isTotalInt defV (pr.addr sA) &&
          symTermEq (pr.addr sA) St && symTermEq (pr.opnd o) (.const z) then
        some ⟨pr, [], cpaReads St z, [⟨St, .w16, z.toNat / 2⟩], [], false⟩ else none
    | none => do
      let (Dt, St, Pt) ← T.cpaS.lookup (gi.site, n)
      if isTotalInt defV (pr.addr dA) && symTermEq (pr.addr dA) Dt && isTotalInt defV (pr.addr sA) &&
          symTermEq (pr.addr sA) St && symTermEq (pr.opnd o) (selpSz Pt) then
        some ⟨pr, [], cpaReadsP St Pt, [⟨St, .w16, 8⟩], [], false⟩ else none
  | _, _ => none

theorem selpSz_eval1 {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {P : SymTerm}
    (h : P.evalVal envV M₀ = some (.int 1)) : (selpSz P).evalVal envV M₀ = some (.int 16) := by
  simp [selpSz, SymTerm.evalVal, h, Fn3.evalVal, Fn3.eval]

theorem selpSz_eval0 {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {P : SymTerm}
    (h : P.evalVal envV M₀ = some (.int 0)) : (selpSz P).evalVal envV M₀ = some (.int 0) := by
  simp [selpSz, SymTerm.evalVal, h, Fn3.evalVal, Fn3.eval]

variable {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}

theorem tcCaseS_sound (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid)
    {envV : Var → Option (Val 𝕜)} (henv : EnvExtends L E.ntid c i_th envV) {T : TcCfgS}
    (hldmT : ∀ key A, T.ldm.lookup key = some A → A.evalVal envV M₀ = envV (tcVar key.1 5 0 key.2))
    (hmmaT : ∀ key As Bs Cs, T.mma.lookup key = some (As, Bs, Cs) →
      (∀ (j : Nat) t, As[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 7 j key.2)) ∧
      (∀ (j : Nat) t, Bs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 8 j key.2)) ∧
      (∀ (j : Nat) t, Cs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 9 j key.2)))
    (hcpaT : ∀ key Dt St z, T.cpa.lookup key = some (Dt, St, z) →
      Dt.evalVal envV M₀ = envV (tcVar key.1 10 0 key.2) ∧ St.evalVal envV M₀ = envV (tcVar key.1 11 0 key.2) ∧
      envV (tcVar key.1 12 0 key.2) = some (.int z))
    (hcpaST : ∀ key Dt St Pt, T.cpaS.lookup key = some (Dt, St, Pt) →
      Dt.evalVal envV M₀ = envV (tcVar key.1 10 0 key.2) ∧ St.evalVal envV M₀ = envV (tcVar key.1 11 0 key.2) ∧
      (selpSz Pt).evalVal envV M₀ = envV (tcVar key.1 12 0 key.2) ∧
      (Pt.evalVal envV M₀ = some (.int 0) ∨ Pt.evalVal envV M₀ = some (.int 1)))
    {pr : PureRegs} {gi : GInstr} {res : PureExecResult}
    (h : tcCaseS T (paramSpecIntVar ps) pr gi = some res)
    (hstv : ∀ b ∈ res.stvBases, ∀ p : Nat,
      b.addr.evalVal envV M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) :
    SymStmtT (L.cta c.val) i_th.val envV M₀ (readsFootprint envV M₀ res.reads) T.K
      pr.toSymRegs (.instr gi) res.regs.toSymRegs res.writes res.mayExit := by
  have hmono : ∀ v, paramSpecIntVar ps v = true → defIntVar E v = true := paramSpecIntVar_le_defIntVar hps
  have hvar : DefTotalInt envV (defIntVar E) := defTotalInt_of_extends hL henv
  have htr : ∀ x, isTotalInt (paramSpecIntVar ps) x = true → isTotalInt (defIntVar E) x = true :=
    isTotalInt_mono' hmono
  unfold tcCaseS at h
  split at h
  · -- ldmatrix
    rename_i tr ds a hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, A, hA, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hatot, hAeq⟩ := hc
    have hAe : pr.addr a = A := (symTermEq_iff _ _).mp hAeq
    have hatot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr a) = true := by
      rw [PureRegs.toSymRegs_addr]; exact htr _ hatot
    have hs := SymStmtT.instr_ldm (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (R_env := readsFootprint envV M₀ []) (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn)
      (fun th p hr hbase hp => by
        rw [← hldmT _ _ hA, ← hAe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hatot' hp)
    refine SymStmtT.weaken ?_ (fun rf hrf τ k => ?_) hs
    · show (setTcP pr gi.site 4 n ds).base = (setTc pr.toSymRegs gi.site 4 n ds).base
      rw [setTc_base]; exact setTcP_base_gen _ _ _ ds 0 pr
    · have := hrf τ k
      rwa [setTcP_get]
  · -- mma.sync
    rename_i sp ty d a b cc f hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, ⟨As, Bs, Cs⟩, hT, h⟩ := h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨ha, hb⟩, hcc⟩ := hc
    obtain ⟨hA, hB, hC⟩ := hmmaT _ _ _ _ hT
    have conv : ∀ (rs : List (Reg B32)) (ts : List SymTerm) (role : Nat), regsEq pr rs ts = true →
        (∀ (j : Nat) t, ts[j]? = some t → t.evalVal envV M₀ = envV (tcVar gi.site role j n)) →
        ∀ (j : Nat) (x : Reg B32), rs[j]? = some x →
          (pr.toSymRegs.get B32 x.idx).evalVal envV M₀ = envV (tcVar gi.site role j n) := by
      intro rs ts role heq hts j x hj
      obtain ⟨t, ht, hget⟩ := regsEq_get heq j x hj
      rw [PureRegs.toSymRegs_get, hget]; exact hts j t ht
    have hs := SymStmtT.instr_mma (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
      (R_env := readsFootprint envV M₀ []) (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn)
      (conv a As 7 ha hA) (conv b Bs 8 hb hB) (conv cc Cs 9 hcc hC)
    refine SymStmtT.weaken ?_ (fun rf hrf τ k => ?_) hs
    · show (setTcP pr gi.site 6 n d).base = (setTc pr.toSymRegs gi.site 6 n d).base
      rw [setTc_base]; exact setTcP_base_gen _ _ _ d 0 pr
    · have := hrf τ k
      rwa [setTcP_get]
  · -- cp.async
    rename_i dA sA size o hguard hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    have hdtot' : ∀ x, isTotalInt (paramSpecIntVar ps) x = true → isTotalInt (defIntVar E) x = true := htr
    split at h
    · rename_i Dt St z hT
      split_ifs at h with hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hdtot, hDeq⟩, hstot⟩, hSeq⟩, hOeq⟩ := hc
      have hDe : pr.addr dA = Dt := (symTermEq_iff _ _).mp hDeq
      have hSe : pr.addr sA = St := (symTermEq_iff _ _).mp hSeq
      have hOe : pr.opnd o = .const z := (symTermEq_iff _ _).mp hOeq
      obtain ⟨hDv, hSv, hZv⟩ := hcpaT _ _ _ _ hT
      have hdtot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr dA) = true := by
        rw [PureRegs.toSymRegs_addr]; exact htr _ hdtot
      have hstot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr sA) = true := by
        rw [PureRegs.toSymRegs_addr]; exact htr _ hstot
      have hsrcE : ∀ (th : Thread 𝕜) (p : Nat), pr.toSymRegs.DescribesVal envV M₀ th.regs →
          pr.toSymRegs.BaseReadsVal envV M₀ th → th.addr? sA = some p → St.evalVal envV M₀ = some (.int p) := by
        intro th p hr hbase hp
        rw [← hSe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .global) hvar hr hbase hstot' hp
      refine SymStmtT.instr_cpa (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
        (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn) ?_ ?_ ?_ ?_
      · intro th p hr hbase hp
        rw [← hDv, ← hDe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hdtot' hp
      · intro th p hr hbase hp
        rw [← hSv]; exact hsrcE th p hr hbase hp
      · rw [hZv, PureRegs.toSymRegs_opnd, hOe]; rfl
      · intro th p hr hbase hp hal z' hz' j hj
        rw [PureRegs.toSymRegs_opnd, hOe] at hz'
        simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hz'
        subst hz'
        have hSp := hsrcE th p hr hbase hp
        have hjlt : j < z.toNat / 2 := by omega
        have hp64 : p < 2 ^ 64 := by
          have := PtxSem.Symbolic.Reconstruct.StepVal.thread_addr?_lt (w := .w64) hp
          exact this
        have hno := hstv ⟨St, .w16, z.toNat / 2⟩ (List.mem_singleton_self _) p hSp hp64 j hjlt
        refine ⟨⟨.const 1, vecCellTerm St ⟨.b, .w16⟩ j, .w16⟩, ?_, rfl, ?_, rfl, ?_⟩
        · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjlt, rfl⟩
        · have hStot : isTotalInt (defIntVar E) St = true := by rw [← hSe]; exact htr _ hstot
          have := vecCell_evalVal (t := ⟨.b, .w16⟩) (j := j) hvar hStot hSp hno
          simpa [Width.bytes, Nat.mul_comm] using this
        · simp only [Width.bytes]; omega
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨Dt, St, Pt⟩, hT, h⟩ := h
      split_ifs at h with hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hdtot, hDeq⟩, hstot⟩, hSeq⟩, hOeq⟩ := hc
      have hDe : pr.addr dA = Dt := (symTermEq_iff _ _).mp hDeq
      have hSe : pr.addr sA = St := (symTermEq_iff _ _).mp hSeq
      have hOe : pr.opnd o = selpSz Pt := (symTermEq_iff _ _).mp hOeq
      obtain ⟨hDv, hSv, hZv, hP01⟩ := hcpaST _ _ _ _ hT
      have hdtot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr dA) = true := by
        rw [PureRegs.toSymRegs_addr]; exact htr _ hdtot
      have hstot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr sA) = true := by
        rw [PureRegs.toSymRegs_addr]; exact htr _ hstot
      have hsrcE : ∀ (th : Thread 𝕜) (p : Nat), pr.toSymRegs.DescribesVal envV M₀ th.regs →
          pr.toSymRegs.BaseReadsVal envV M₀ th → th.addr? sA = some p → St.evalVal envV M₀ = some (.int p) := by
        intro th p hr hbase hp
        rw [← hSe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .global) hvar hr hbase hstot' hp
      refine SymStmtT.instr_cpa (L := L.cta c.val) (tid := i_th.val) (envV := envV) (M₀ := M₀)
        (K := T.K) (r := pr.toSymRegs) hi hguard (occOf_sound hn) ?_ ?_ ?_ ?_
      · intro th p hr hbase hp
        rw [← hDv, ← hDe, ← PureRegs.toSymRegs_addr]
        exact addr_evalVal_of_totalInt (sp := .shared) hvar hr hbase hdtot' hp
      · intro th p hr hbase hp
        rw [← hSv]; exact hsrcE th p hr hbase hp
      · rw [← hZv, PureRegs.toSymRegs_opnd, hOe]
      · intro th p hr hbase hp hal z' hz' j hj
        rw [PureRegs.toSymRegs_opnd, hOe] at hz'
        rcases hP01 with hP0 | hP1
        · rw [selpSz_eval0 hP0] at hz'
          simp only [Option.some.injEq, Val.int.injEq] at hz'
          subst hz'; simp at hj
        · rw [selpSz_eval1 hP1] at hz'
          simp only [Option.some.injEq, Val.int.injEq] at hz'
          subst hz'
          have hSp := hsrcE th p hr hbase hp
          have hjlt : j < 8 := by simp at hj; omega
          have hp64 : p < 2 ^ 64 := by
            have := PtxSem.Symbolic.Reconstruct.StepVal.thread_addr?_lt (w := .w64) hp
            exact this
          have hno := hstv ⟨St, .w16, 8⟩ (List.mem_singleton_self _) p hSp hp64 j hjlt
          refine ⟨⟨Pt, vecCellTerm St ⟨.b, .w16⟩ j, .w16⟩, ?_, hP1, ?_, rfl, ?_⟩
          · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjlt, rfl⟩
          · have hStot : isTotalInt (defIntVar E) St = true := by rw [← hSe]; exact htr _ hstot
            have := vecCell_evalVal (t := ⟨.b, .w16⟩) (j := j) hvar hStot hSp hno
            simpa [Width.bytes, Nat.mul_comm] using this
          · simp only [Width.bytes]; omega
  · cases h

def pathExecTS (fuel : Nat) (D : ExecCfg) (T : TcCfgS) (block : Dim3) (ps : List ParamSpec)
    (rm : SymTerm → SymTerm) (dec : SymTerm → Option Bool) (pr : PureRegs) :
    Stmt → Option PureExecResult
  | .skip => pureExecStmtD D block ps pr .skip
  | .instr gi =>
    if isNoRegI gi then some ⟨pr, [], [], [], [], false⟩
    else if isShvI gi then shvCase T.toTcCfg (paramSpecIntVar ps) pr gi
    else if isTcI gi.instr then tcCaseS T (paramSpecIntVar ps) pr gi
    else (pureExecStmtD D block ps pr (.instr gi)).map fun r => { r with regs := Sol.mapRegs rm r.regs }
  | .seq s₁ s₂ => do
    let o₁ ← pathExecTS fuel D T block ps rm dec pr s₁
    let o₂ ← pathExecTS fuel D T block ps rm dec o₁.regs s₂
    if o₁.mayExit && !o₂.writes.isEmpty then none
    else some ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match dec (pr.guard c) with
    | some true => pathExecTS fuel D T block ps rm dec pr s₁
    | some false => pathExecTS fuel D T block ps rm dec pr s₂
    | none => if tcFreeS (.ite c s₁ s₂) then pureExecStmtD D block ps pr (.ite c s₁ s₂) else none
  | .doWhile b c =>
    Sol.loopL (fun p => pathExecTS fuel D T block ps rm dec p b) (fun r => dec (r.guard c)) fuel pr

theorem pathExecTS_sound {fuel : Nat} {D : ExecCfg} {T : TcCfgS} {rm : SymTerm → SymTerm}
    {dec : SymTerm → Option Bool}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid)
    {envV : Var → Option (Val 𝕜)} (henv : EnvExtends L E.ntid c i_th envV)
    (hshfl : ∀ site T, D.shfls.lookup site = some T → T.evalVal envV M₀ = envV (.warpValue site 1 0))
    (hldsh : ∀ site A, D.ldsh.lookup site = some A → A.evalVal envV M₀ = envV (.warpValue site 2 1))
    (hstsh : ∀ site A V, D.stsh.lookup site = some (A, V) →
      A.evalVal envV M₀ = envV (.warpValue site 3 1) ∧ V.evalVal envV M₀ = envV (.warpValue site 3 0))
    (hldmT : ∀ key A, T.ldm.lookup key = some A → A.evalVal envV M₀ = envV (tcVar key.1 5 0 key.2))
    (hmmaT : ∀ key As Bs Cs, T.mma.lookup key = some (As, Bs, Cs) →
      (∀ (j : Nat) t, As[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 7 j key.2)) ∧
      (∀ (j : Nat) t, Bs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 8 j key.2)) ∧
      (∀ (j : Nat) t, Cs[j]? = some t → t.evalVal envV M₀ = envV (tcVar key.1 9 j key.2)))
    (hcpaT : ∀ key Dt St z, T.cpa.lookup key = some (Dt, St, z) →
      Dt.evalVal envV M₀ = envV (tcVar key.1 10 0 key.2) ∧ St.evalVal envV M₀ = envV (tcVar key.1 11 0 key.2) ∧
      envV (tcVar key.1 12 0 key.2) = some (.int z))
    (hcpaST : ∀ key Dt St Pt, T.cpaS.lookup key = some (Dt, St, Pt) →
      Dt.evalVal envV M₀ = envV (tcVar key.1 10 0 key.2) ∧ St.evalVal envV M₀ = envV (tcVar key.1 11 0 key.2) ∧
      (selpSz Pt).evalVal envV M₀ = envV (tcVar key.1 12 0 key.2) ∧
      (Pt.evalVal envV M₀ = some (.int 0) ∨ Pt.evalVal envV M₀ = some (.int 1)))
    (hldvT : ∀ site A, T.ldv.lookup site = some A → A.evalVal envV M₀ = envV (.warpValue site 2 1))
    (hstwT : ∀ site A V, T.stw.lookup site = some (A, V) →
      A.evalVal envV M₀ = envV (.warpValue site 3 1) ∧ V.evalVal envV M₀ = envV (.warpValue site 3 0))
    (hce : Sol.RegMapSound rm envV M₀)
    (hdec : ∀ g b, dec g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0))) :
    ∀ {s : Stmt} {pr : PureRegs} {res : PureExecResult},
      pathExecTS fuel D T block ps rm dec pr s = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmtT (L.cta c.val) i_th.val envV M₀ (readsFootprint envV M₀ res.reads) T.K
        pr.toSymRegs s res.regs.toSymRegs res.writes res.mayExit
  | .skip, pr, res, h, hfitM0, hstv, hite =>
    ofSymStmt T.K (pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh h hfitM0 hstv hite) rfl
  | .instr gi, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecTS] at h
    split_ifs at h with hsv hsh htc
    · cases h; exact symStmtT_noReg hsv
    · exact shvCase_sound (T := T.toTcCfg) hps hL c i_th henv hldvT hstwT h
    · exact tcCaseS_sound hps hL c i_th henv hldmT hmmaT hcpaT hcpaST h hstv
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      have hs := pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hr hfitM0 hstv hite
      have hs' := ofSymStmt T.K hs (by simp [tcFreeS, htc])
      exact SymStmtT.weaken (r₁ := r.regs.toSymRegs) rfl (fun rf hrf => Sol.describesVal_mapRegs hce r.regs rf hrf) hs'
  | .doWhile b cg, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecTS] at h
    exact loopLT_sound hdec (fun h' => pathExecTS_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh
      hstsh hldmT hmmaT hcpaT hcpaST hldvT hstwT hce hdec h') fuel h hfitM0 hstv hite
  | .seq s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecTS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin with hbad
    cases hfin
    have hs1 := pathExecTS_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hcpaST hldvT hstwT
      hce hdec h1
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_left _ hb))
      (fun g hg => hite g (List.mem_append_left _ hg))
    have hs2 := pathExecTS_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hcpaST hldvT hstwT
      hce hdec h2
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_right _ hb))
      (fun g hg => hite g (List.mem_append_right _ hg))
    refine .seq (fun he1 sw hmem _ _ => ?_)
      (symStmtT_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
      (symStmtT_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)
    have hemp : o₂.writes = [] := by
      rw [he1, Bool.true_and, Bool.not_eq_true'] at hbad
      exact List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false hbad)
    rw [hemp] at hmem; cases hmem
  | .ite cg s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecTS] at h
    have hguard_eq : pr.toSymRegs.guard cg = pr.guard cg := pr.toSymRegs_guard cg
    cases hd : dec (pr.guard cg) with
    | none =>
      rw [hd] at h
      dsimp only at h
      split_ifs at h with hfree
      exact ofSymStmt T.K (pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh h
        hfitM0 hstv hite) hfree
    | some b =>
      rw [hd] at h
      have hev := hdec _ b hd
      cases b with
      | true =>
        have hs := pathExecTS_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hcpaST hldvT hstwT
          hce hdec h hfitM0 hstv hite
        exact .ite_true (by rw [hguard_eq]; simpa using hev) hs
      | false =>
        have hs := pathExecTS_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hldmT hmmaT hcpaT hcpaST hldvT hstwT
          hce hdec h hfitM0 hstv hite
        exact .ite_false (by rw [hguard_eq]; simpa using hev) hs

end Sol.Tc.SymTc
