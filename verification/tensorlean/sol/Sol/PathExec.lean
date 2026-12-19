import Sol.Conc

/-!
# Path-wise symbolic execution

TensorLean's `pureExecStmt` refuses an `ite` whose branches store to global memory: it merges
both branches, and a merged store would need the branch condition in its guard. Our kernels
store inside branches (a vector store on one side, guarded scalar stores on the other).

`pathExec` follows one thread's path instead: at an `ite` with stores it asks an oracle `dec`
which branch the guard takes, and runs only that branch. Everything else is `pureExecStmt`.
`pathExec_sound` proves the result is a `SymStmt` derivation for any thread whose guards evaluate
as the oracle says, so the release's `SymStmt.toThreadSim` and grid soundness theorems apply.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol

def pathExec (block : Dim3) (ps : List ParamSpec) (rm : SymTerm → SymTerm) (dec : SymTerm → Option Bool)
    (pr : PureRegs) :
    Stmt → Option PureExecResult
  | .skip => pureExecStmt block ps pr .skip
  | .instr gi => (pureExecStmt block ps pr (.instr gi)).map fun r => { r with regs := mapRegs rm r.regs }
  | .seq s₁ s₂ => do
    let o₁ ← pathExec block ps rm dec pr s₁
    let o₂ ← pathExec block ps rm dec o₁.regs s₂
    if o₁.mayExit && !o₂.writes.isEmpty then none
    else some ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ =>
    match pureExecStmt block ps pr (.ite c s₁ s₂) with
    | some r => some r
    | none =>
      match dec (pr.guard c) with
      | some true => pathExec block ps rm dec pr s₁
      | some false => pathExec block ps rm dec pr s₂
      | none => none
  | .doWhile _ _ => none

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem pathExec_sound
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {rm : SymTerm → SymTerm} {dec : SymTerm → Option Bool}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid)
    (hce : RegMapSound rm (gridEnvV L E.ntid c i_th) M₀)
    (hdec : ∀ g b, dec g = some b →
      g.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int (if b then 1 else 0))) :
    ∀ {s : Stmt} {pr : PureRegs} {res : PureExecResult},
      pathExec block ps rm dec pr s = some res →
      (∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int (if b then 1 else 0))) →
      SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
        (readsFootprint (gridEnvV L E.ntid c i_th) M₀ res.reads)
        pr.toSymRegs s res.regs.toSymRegs res.writes res.mayExit
  | .skip, pr, res, h, hfitM0, hstv, hite =>
    pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th h hfitM0 hstv hite
  | .instr gi, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExec, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    have hs := pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th hr hfitM0 hstv hite
    exact SymStmt.weaken (r₁ := r.regs.toSymRegs) rfl (fun rf hrf => describesVal_mapRegs hce r.regs rf hrf) hs
  | .doWhile _ _, pr, res, h, _, _, _ => by simp [pathExec] at h
  | .seq s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pathExec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin with hbad
    cases hfin
    have hs1 := pathExec_sound hps hL hcluster hbx hby hbz hbsize c i_th hce hdec h1
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_left _ hb))
      (fun g hg => hite g (List.mem_append_left _ hg))
    have hs2 := pathExec_sound hps hL hcluster hbx hby hbz hbsize c i_th hce hdec h2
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
    simp only [pathExec] at h
    cases hp : pureExecStmt block ps pr (.ite cg s₁ s₂) with
    | some r =>
      rw [hp] at h; cases h
      exact pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th hp hfitM0 hstv hite
    | none =>
      rw [hp] at h
      have hguard_eq : pr.toSymRegs.guard cg = pr.guard cg := pr.toSymRegs_guard cg
      cases hd : dec (pr.guard cg) with
      | none => rw [hd] at h; cases h
      | some b =>
        rw [hd] at h
        have hev := hdec _ b hd
        cases b with
        | true =>
          have hs := pathExec_sound hps hL hcluster hbx hby hbz hbsize c i_th hce hdec h hfitM0 hstv hite
          exact .ite_true (by rw [hguard_eq]; simpa using hev) hs
        | false =>
          have hs := pathExec_sound hps hL hcluster hbx hby hbz hbsize c i_th hce hdec h hfitM0 hstv hite
          exact .ite_false (by rw [hguard_eq]; simpa using hev) hs

end Sol

#print axioms Sol.pathExec_sound
