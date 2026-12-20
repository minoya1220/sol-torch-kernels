import Sol.PathGridD
import Sol.PathExecL
import Sol.WarpEnv2
import Reconstruct.WarpShared

/-!
# Grid assembly for kernels with shared memory, barriers and lane-0 broadcasts

`pathExecL_grid_finalMem_sh` is `pathExecD_grid_finalMem_sh` (`Sol/PathGridSh.lean`) for the looping
executor `pathExecL`. As there, the CTA obligation is discharged by
`CTAAuxSound.ofShared`: the executor settings may differ per thread (`D c i`), `Dsh c` designates
each shared cell's value in CTA `c`, and `hst` / `hld` say the stores write and the loads read the
designated values.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem pathExecL_grid_finalMem_sh (fuel : Nat)
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜} {body : Stmt}
    (D : Fin L.nctaid.size → Fin E.ntid → ExecCfg)
    (Dsh : Fin L.nctaid.size → Nat → Option (Val 𝕜))
    (envV : Fin L.nctaid.size → Fin E.ntid → Var → Option (Val 𝕜))
    (rm : Fin L.nctaid.size → Fin E.ntid → SymTerm → SymTerm)
    (dec : Fin L.nctaid.size → Fin E.ntid → SymTerm → Option Bool)
    (res : Fin L.nctaid.size → Fin E.ntid → PureExecResult)
    (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L) (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hspine : contOK [body] = true) (hcollb : collOK2 body = true)
    (henv : ∀ c i, EnvExtends L E.ntid c i (envV c i))
    (hshfl : ∀ c i site T, (D c i).shfls.lookup site = some T →
      T.evalVal (envV c i) M₀ = envV c i (.warpValue site 1 0))
    (hldsh : ∀ c i site A, (D c i).ldsh.lookup site = some A →
      A.evalVal (envV c i) M₀ = envV c i (.warpValue site 2 1))
    (hstsh : ∀ c i site A V, (D c i).stsh.lookup site = some (A, V) →
      A.evalVal (envV c i) M₀ = envV c i (.warpValue site 3 1) ∧
        V.evalVal (envV c i) M₀ = envV c i (.warpValue site 3 0))
    (hpart : ∀ c, ∀ g ∈ shfls body, ∀ (d : Reg B32) (a : Operand B32) (k : Int) (m : Operand B32),
      g.instr = .shfl .bfly d none a (.imm k) (.imm 31) m →
      ∀ i j : Fin E.ntid, j.val = i.val / 32 * 32 + (i.val % 32 ^^^ k.toNat) →
        envV c i (.warpValue g.site 0 0) = envV c j (.warpValue g.site 1 0))
    (hidx : ∀ c, ∀ g ∈ shfls body, ∀ (d : Reg B32) (a : Operand B32) (m : Operand B32),
      g.instr = .shfl .idx d none a (.imm 0) (.imm 31) m →
      ∀ i j : Fin E.ntid, j.val = i.val / 32 * 32 →
        envV c i (.warpValue g.site 0 0) = envV c j (.warpValue g.site 1 0))
    (hst : ∀ c (i : Fin E.ntid) (g : GInstr) (t : ITy) (a : Address Space.shared.addrTy) (v : Operand B32)
      (p q : Nat), g.instr = .st .shared t .w32 a v →
      envV c i (.warpValue g.site 3 1) = some (.int p) → (L.cta c.val).placeOf i.val .shared p 4 = some q →
      Dsh c q = envV c i (.warpValue g.site 3 0))
    (hld : ∀ c (i : Fin E.ntid) (g : GInstr) (t : ITy) (d : Reg B32) (a : Address Space.shared.addrTy)
      (p q : Nat), g.instr = .ld .shared t .w32 d a →
      envV c i (.warpValue g.site 2 1) = some (.int p) → (L.cta c.val).placeOf i.val .shared p 4 = some q →
      Dsh c q = envV c i (.warpValue g.site 2 0))
    (hce : ∀ c i, RegMapSound (rm c i) (envV c i) M₀)
    (hdec : ∀ c i g b, dec c i g = some b →
      g.evalVal (envV c i) M₀ = some (.int (if b then 1 else 0)))
    (hcert : ∀ c i, pathExecL fuel (D c i) block ps (rm c i) (dec c i) initPureRegs0 body = some (res c i))
    (hfitM0 : ∀ c i a_r w_r, readsFootprint (envV c i) M₀ (res c i).reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ c i, ∀ b ∈ (res c i).stvBases, ∀ p : Nat,
        b.addr.evalVal (envV c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ c i, ∀ g ∈ (res c i).iteGuards,
        ∃ b : Bool, g.evalVal (envV c i) M₀ = some (.int (if b then 1 else 0)))
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀) (hM0_le8 : M₀.CellsLe8)
    (hrsi : GridReadsSeeInitial M₀ envV (fun c i => (res c i).writes)
      (fun c i => readsFootprint (envV c i) M₀ (res c i).reads))
    (hone : GridOneWriter M₀ envV (fun c i => (res c i).writes))
    (hw8 : ∀ c i, ∀ sw ∈ (res c i).writes, sw.width.bytes ≤ 8)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ (res c i).writes → sw.RunsAt (envV c i) M₀ a →
      ∃ (c' : Fin L.nctaid.size) (i' : Fin E.ntid) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ (res c' i').writes ∧ sw'.width = sw.width ∧ sw'.RunsAt (envV c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envV c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ envV (fun c i => (res c i).writes) a →
      g_f.global.rd a = M₀.rd a) := by
  have sd : ∀ c i, SymStmt (L.cta c.val) i.val (envV c i) M₀ (readsFootprint (envV c i) M₀ (res c i).reads)
      initPureRegs0.toSymRegs body (res c i).regs.toSymRegs (res c i).writes (res c i).mayExit :=
    fun c i => pathExecL_sound (fuel := fuel) (D := D c i) hps hL hcluster hbx hby hbz hbsize c i (henv c i) (hshfl c i) (hldsh c i) (hstsh c i) (hce c i)
      (hdec c i) (hcert c i) (hfitM0 c i) (hstv c i) (hite c i)
  have hinit : ∀ c i (rf : RegFile 𝕜),
      initPureRegs0.toSymRegs.DescribesVal (envV c i) M₀ rf ∧
      initPureRegs0.toSymRegs.BaseReadsVal (envV c i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := (L.cta c.val).sharedBase i.val } := by
    intro c i rf
    exact PtxSem.Symbolic.Reconstruct.StepVal.initSymRegs0_init_val
      (fun cc k => by rw [henv c i _ (fun _ _ _ h => by cases h)]; simp [gridEnvV, threadEnv])
      (cta_cluster c.val hcluster) rf
  exact sgrid_finished_finalMem_sound_of_noClc
    (sim := fun c i => (sd c i).toThreadSim (hinit c i))
    (aux := fun c => CTAAuxSound.ofShared (fun i => hinit c i) (fun i => sd c i) (Dsh c) hspine hcollb (hpart c) (hidx c)
      (fun i => hst c i) (fun i => hld c i))
    (fun c loc hloc op hop => by change loc.inflight = [] ∧ _ at hloc; rw [hloc.1] at hop; cases hop)
    regs hdisj hM0_le8 hrsi hone hw8 hrun hfin

end Sol

#print axioms Sol.pathExecL_grid_finalMem_sh
