import Sol.PathExec

/-!
# Grid final memory from path-wise runs

Each thread `(c, i)` gets its own run of `pathExec` (with its own constant valuation `ce c i`).
The per-thread `SymStmt` derivations feed the release's `sgrid_finished_finalMem_sound_of_noClc`
through the same wrappers `simOfPureExec` uses.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem pathExec_grid_finalMem
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜} {body : Stmt}
    (rm : Fin L.nctaid.size → Fin E.ntid → SymTerm → SymTerm)
    (dec : Fin L.nctaid.size → Fin E.ntid → SymTerm → Option Bool)
    (res : Fin L.nctaid.size → Fin E.ntid → PureExecResult)
    (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L) (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hbody_nc : stmtIsNoCollAsync body = true)
    (hce : ∀ c i, RegMapSound (rm c i) (gridEnvV L E.ntid c i) M₀)
    (hdec : ∀ c i g b, dec c i g = some b →
      g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (hcert : ∀ c i, pathExec block ps (rm c i) (dec c i) initPureRegs0 body = some (res c i))
    (hfitM0 : ∀ c i a_r w_r, readsFootprint (gridEnvV L E.ntid c i) M₀ (res c i).reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ c i, ∀ b ∈ (res c i).stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ c i, ∀ g ∈ (res c i).iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hM0_le8 : M₀.CellsLe8)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun c i => (res c i).writes)
      (fun c i => readsFootprint (gridEnvV L E.ntid c i) M₀ (res c i).reads))
    (hone : GridOneWriter M₀ (gridEnvV L E.ntid) (fun c i => (res c i).writes))
    (hw8 : ∀ c i, ∀ sw ∈ (res c i).writes, sw.width.bytes ≤ 8)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ (res c i).writes → sw.RunsAt (gridEnvV L E.ntid c i) M₀ a →
      ∃ (c' : Fin L.nctaid.size) (i' : Fin E.ntid) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ (res c' i').writes ∧ sw'.width = sw.width ∧ sw'.RunsAt (gridEnvV L E.ntid c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (gridEnvV L E.ntid c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ (gridEnvV L E.ntid) (fun c i => (res c i).writes) a →
      g_f.global.rd a = M₀.rd a) := by
  let sim0 : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀
        (readsFootprint (gridEnvV L E.ntid c i) M₀ (res c i).reads) (res c i).writes body :=
    fun c i => (pathExec_sound hps hL hcluster hbx hby hbz hbsize c i (hce c i) (hdec c i) (hcert c i)
      (hfitM0 c i) (hstv c i) (hite c i)).toThreadSim (initSymRegs0_init_val hcluster c i M₀)
  exact sgrid_finished_finalMem_sound_of_noClc
    (sim := fun c i => withNoCollAsync hbody_nc (sim0 c i))
    (aux := fun c => ctaAuxSound_of_noCollAsync hbody_nc (sim0 c))
    (noClc_of_ctaAuxSound_of_noCollAsync hbody_nc sim0)
    regs hdisj hM0_le8 hrsi hone hw8 hrun hfin

end Sol

#print axioms Sol.pathExec_grid_finalMem
