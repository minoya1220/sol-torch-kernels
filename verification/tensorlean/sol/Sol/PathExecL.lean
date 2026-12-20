import Sol.RowSumExec

/-!
# Path-wise symbolic execution with loops that run more than once

`pathExecL` is `pathExecD` (`Sol/RowSumExec.lean`) with a loop that runs until its exit guard is
decided false after the body, at most `fuel` times (`loopL`). `pathExecL_sound` gives the `SymStmt`
derivation the grid theorem takes, by `SymStmt.doWhile_step` for each repeated iteration and
`SymStmt.doWhile_base` for the last.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol

/-- Runs a loop body `f` from `pr` until the exit guard `g` is decided false, at most `n` times. -/
def loopL (f : PureRegs → Option PureExecResult) (g : PureRegs → Option Bool) :
    Nat → PureRegs → Option PureExecResult
  | 0, _ => none
  | n + 1, pr => do
    let o ← f pr
    if o.mayExit then none
    else match g o.regs with
      | some false => some o
      | some true => do
        let o₂ ← loopL f g n o.regs
        some ⟨o₂.regs, o.writes ++ o₂.writes, o.reads ++ o₂.reads,
              o.stvBases ++ o₂.stvBases, o.iteGuards ++ o₂.iteGuards, o₂.mayExit⟩
      | none => none

def pathExecL (fuel : Nat) (D : ExecCfg) (block : Dim3) (ps : List ParamSpec) (rm : SymTerm → SymTerm)
    (dec : SymTerm → Option Bool) (pr : PureRegs) :
    Stmt → Option PureExecResult
  | .skip => pureExecStmtD D block ps pr .skip
  | .instr gi => (pureExecStmtD D block ps pr (.instr gi)).map fun r => { r with regs := mapRegs rm r.regs }
  | .seq s₁ s₂ => do
    let o₁ ← pathExecL fuel D block ps rm dec pr s₁
    let o₂ ← pathExecL fuel D block ps rm dec o₁.regs s₂
    if o₁.mayExit && !o₂.writes.isEmpty then none
    else some ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match dec (pr.guard c) with
    | some true => pathExecL fuel D block ps rm dec pr s₁
    | some false => pathExecL fuel D block ps rm dec pr s₂
    | none => pureExecStmtD D block ps pr (.ite c s₁ s₂)
  | .doWhile b c =>
    loopL (fun p => pathExecL fuel D block ps rm dec p b) (fun r => dec (r.guard c)) fuel pr

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A loop run by `loopL` has the `SymStmt` derivation of `.doWhile b cg`, given one for each run of
its body. -/
theorem loopL_sound {Lc : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b : Stmt} {cg : Guard} {dec : SymTerm → Option Bool} {f : PureRegs → Option PureExecResult}
    (hdec : ∀ g bb, dec g = some bb → g.evalVal envV M₀ = some (.int (if bb then 1 else 0)))
    (hf : ∀ {pr : PureRegs} {res : PureExecResult}, f pr = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmt Lc tid envV M₀ (readsFootprint envV M₀ res.reads)
        pr.toSymRegs b res.regs.toSymRegs res.writes res.mayExit) :
    ∀ (n : Nat) {pr : PureRegs} {res : PureExecResult},
      loopL f (fun r => dec (r.guard cg)) n pr = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmt Lc tid envV M₀ (readsFootprint envV M₀ res.reads)
        pr.toSymRegs (.doWhile b cg) res.regs.toSymRegs res.writes res.mayExit
  | 0, pr, res, h, _, _, _ => by simp [loopL] at h
  | n + 1, pr, res, h, hfitM0, hstv, hite => by
    simp only [loopL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o, h1, hfin⟩ := h
    split_ifs at hfin with hex
    simp only [Bool.not_eq_true] at hex
    cases hd : dec (o.regs.guard cg) with
    | none => rw [hd] at hfin; cases hfin
    | some bb =>
      rw [hd] at hfin
      cases bb with
      | false =>
        cases hfin
        have hs := hf h1 hfitM0 hstv hite
        have hev := hdec _ false hd
        have hguard_eq : res.regs.toSymRegs.guard cg = res.regs.guard cg := res.regs.toSymRegs_guard cg
        rw [hex] at hs
        rw [hex]
        exact .doWhile_base (by rw [hguard_eq]; simpa using hev) hs
      | true =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfin
        obtain ⟨o₂, h2, hfin⟩ := hfin
        cases hfin
        have hs1 := hf h1
          (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
          (fun b hb => hstv b (List.mem_append_left _ hb))
          (fun g hg => hite g (List.mem_append_left _ hg))
        have hs2 := loopL_sound hdec hf n h2
          (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
          (fun b hb => hstv b (List.mem_append_right _ hb))
          (fun g hg => hite g (List.mem_append_right _ hg))
        have hev := hdec _ true hd
        have hguard_eq : o.regs.toSymRegs.guard cg = o.regs.guard cg := o.regs.toSymRegs_guard cg
        rw [hex] at hs1
        exact .doWhile_step (by rw [hguard_eq]; simpa using hev)
          (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
          (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)

theorem pathExecL_sound {fuel : Nat}
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {D : ExecCfg} {rm : SymTerm → SymTerm} {dec : SymTerm → Option Bool}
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
    (hce : RegMapSound rm envV M₀)
    (hdec : ∀ g b, dec g = some b → g.evalVal envV M₀ = some (.int (if b then 1 else 0))) :
    ∀ {s : Stmt} {pr : PureRegs} {res : PureExecResult},
      pathExecL fuel D block ps rm dec pr s = some res →
      (∀ a_r w_r, readsFootprint envV M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal envV M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal envV M₀ = some (.int (if b then 1 else 0))) →
      SymStmt (L.cta c.val) i_th.val envV M₀ (readsFootprint envV M₀ res.reads)
        pr.toSymRegs s res.regs.toSymRegs res.writes res.mayExit
  | .skip, pr, res, h, hfitM0, hstv, hite =>
    pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh h hfitM0 hstv hite
  | .instr gi, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecL, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    have hs := pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hr hfitM0 hstv hite
    exact SymStmt.weaken (r₁ := r.regs.toSymRegs) rfl (fun rf hrf => describesVal_mapRegs hce r.regs rf hrf) hs
  | .doWhile b cg, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecL] at h
    exact loopL_sound hdec (fun h' => pathExecL_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh
      hstsh hce hdec h') fuel h hfitM0 hstv hite
  | .seq s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin with hbad
    cases hfin
    have hs1 := pathExecL_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hce hdec h1
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_left _ hb))
      (fun g hg => hite g (List.mem_append_left _ hg))
    have hs2 := pathExecL_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hce hdec h2
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_right _ hb))
      (fun g hg => hite g (List.mem_append_right _ hg))
    refine .seq (fun he1 sw hmem _ _ => ?_)
      (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
      (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)
    have hemp : o₂.writes = [] := by
      rw [he1, Bool.true_and, Bool.not_eq_true'] at hbad
      exact List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false hbad)
    rw [hemp] at hmem; cases hmem
  | .ite cg s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExecL] at h
    have hguard_eq : pr.toSymRegs.guard cg = pr.guard cg := pr.toSymRegs_guard cg
    cases hd : dec (pr.guard cg) with
    | none =>
      rw [hd] at h
      exact pureExecStmtD_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh h hfitM0 hstv hite
    | some b =>
      rw [hd] at h
      have hev := hdec _ b hd
      cases b with
      | true =>
        have hs := pathExecL_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hce hdec h hfitM0 hstv hite
        exact .ite_true (by rw [hguard_eq]; simpa using hev) hs
      | false =>
        have hs := pathExecL_sound hps hL hcluster hbx hby hbz hbsize c i_th henv hshfl hldsh hstsh hce hdec h hfitM0 hstv hite
        exact .ite_false (by rw [hguard_eq]; simpa using hev) hs

end Sol

#print axioms Sol.pathExecL_sound
