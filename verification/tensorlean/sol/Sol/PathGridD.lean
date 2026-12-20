import Sol.RowSumExec
import Sol.WarpEnv

/-!
# Grid assembly for kernels with full-warp butterfly shuffles

`pathExecD_grid_finalMem` is `pathExec_grid_finalMem` (`Sol/PathGrid.lean`) for the fork's
executor: every thread's run is certified by `pathExecD` under its own valuation `envV c i`, which
extends `gridEnvV` with the values the warp shuffles exchange, and the warp steps are covered by
`CTAAuxSound.ofBflyShfl`. `stagesWF` and the lemmas after it build such valuations from a list of
shuffle stages (site, lane mask, source term) and discharge the shuffle hypotheses.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.WarpBfly Sol.WarpEnv

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem cta_cluster {L : Launch 𝕜} (c : Nat) (h : L.cluster = ⟨1, 1, 1⟩) : (L.cta c).cluster = ⟨1, 1, 1⟩ := by
  unfold Launch.cta; split <;> simpa using h

theorem pathExecD_grid_finalMem
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜} {body : Stmt}
    (D : ExecCfg)
    (envV : Fin L.nctaid.size → Fin E.ntid → Var → Option (Val 𝕜))
    (rm : Fin L.nctaid.size → Fin E.ntid → SymTerm → SymTerm)
    (dec : Fin L.nctaid.size → Fin E.ntid → SymTerm → Option Bool)
    (res : Fin L.nctaid.size → Fin E.ntid → PureExecResult)
    (hps : ParamSpecsValid E ps) (hL : E.LaunchFits block L) (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hspine : contOK [body] = true) (hcollb : collOK body = true)
    (henv : ∀ c i, EnvExtends L E.ntid c i (envV c i))
    (hshfl : ∀ c i site T, D.shfls.lookup site = some T →
      T.evalVal (envV c i) M₀ = envV c i (.warpValue site 1 0))
    (hldsh : ∀ c i site A, D.ldsh.lookup site = some A →
      A.evalVal (envV c i) M₀ = envV c i (.warpValue site 2 1))
    (hstsh : ∀ c i site A V, D.stsh.lookup site = some (A, V) →
      A.evalVal (envV c i) M₀ = envV c i (.warpValue site 3 1) ∧
        V.evalVal (envV c i) M₀ = envV c i (.warpValue site 3 0))
    (hpart : ∀ c, ∀ g ∈ shfls body, ∀ (d : Reg B32) (a : Operand B32) (k : Int) (m : Operand B32),
      g.instr = .shfl .bfly d none a (.imm k) (.imm 31) m →
      ∀ i j : Fin E.ntid, j.val = i.val / 32 * 32 + (i.val % 32 ^^^ k.toNat) →
        envV c i (.warpValue g.site 0 0) = envV c j (.warpValue g.site 1 0))
    (hce : ∀ c i, RegMapSound (rm c i) (envV c i) M₀)
    (hdec : ∀ c i g b, dec c i g = some b →
      g.evalVal (envV c i) M₀ = some (.int (if b then 1 else 0)))
    (hcert : ∀ c i, pathExecD D block ps (rm c i) (dec c i) initPureRegs0 body = some (res c i))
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
    fun c i => pathExecD_sound hps hL hcluster hbx hby hbz hbsize c i (henv c i) (hshfl c i) (hldsh c i) (hstsh c i) (hce c i)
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
    (aux := fun c => CTAAuxSound.ofBflyShfl (fun i => hinit c i) (fun i => sd c i) hspine hcollb (hpart c))
    (fun c loc hloc op hop => by change loc.inflight = [] at hloc; rw [hloc] at hop; cases hop)
    regs hdisj hM0_le8 hrsi hone hw8 hrun hfin

/-! ## Shuffle stages -/

/-- Each stage's source term reads no environment-dependent function, does not mention its own
site's or a later site's warp values, its site does not come again, and its lane mask is below 32. -/
def stagesWF : List (Nat × Nat × SymTerm) → Bool
  | [] => true
  | (s, k, T) :: rest => envFreeT T && !(T.mentions (isWarpOf (s :: rest.map (·.1)))) &&
      !((rest.map (·.1)).contains s) && decide (k < 32) && stagesWF rest

theorem stagesWF_split : ∀ (pre : List (Nat × Nat × SymTerm)) {post : List (Nat × Nat × SymTerm)}
    {s k : Nat} {T : SymTerm}, stagesWF (pre ++ (s, k, T) :: post) = true →
    envFreeT T = true ∧ T.mentions (isWarpOf (s :: post.map (·.1))) = false ∧
      s ∉ post.map (·.1) ∧ k < 32
  | [], post, s, k, T, h => by
    simp only [List.nil_append, stagesWF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    refine ⟨h.1.1.1.1, h.1.1.1.2, ?_, h.1.2⟩
    intro hm; have := h.1.1.2; simp [hm] at this
  | x :: pre, post, s, k, T, h => by
    obtain ⟨s', k', T'⟩ := x
    simp only [List.cons_append, stagesWF, Bool.and_eq_true] at h
    exact stagesWF_split pre h.2

theorem stage_src {n : Nat} (M₀ : Mem 𝕜) {st : List (Nat × Nat × SymTerm)} (hwf : stagesWF st = true)
    {s k : Nat} {T : SymTerm} (hmem : (s, k, T) ∈ st) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) :
    T.evalVal (stageEnvs M₀ st E i) M₀ = stageEnvs M₀ st E i (.warpValue s 1 0) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  obtain ⟨hT, hm, hpost, _⟩ := stagesWF_split pre hwf
  rw [stageEnvs_src M₀ pre post s k T E i hT hm, stageEnvs_out M₀ pre post s k T E i hpost]

theorem stage_part {n : Nat} (M₀ : Mem 𝕜) {st : List (Nat × Nat × SymTerm)} (hwf : stagesWF st = true)
    {s k : Nat} {T : SymTerm} (hmem : (s, k, T) ∈ st) (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) :
    stageEnvs M₀ st E i (.warpValue s 0 0) = stageEnvs M₀ st E (partner k i) (.warpValue s 1 0) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  obtain ⟨_, _, hpost, _⟩ := stagesWF_split pre hwf
  rw [stageEnvs_in M₀ pre post s k T E i hpost, stageEnvs_out M₀ pre post s k T E _ hpost]

theorem lookup_stages : ∀ {st : List (Nat × Nat × SymTerm)} {s : Nat} {T : SymTerm},
    (st.map fun x => (x.1, x.2.2)).lookup s = some T → ∃ k, (s, k, T) ∈ st
  | [], _, _, h => by simp at h
  | (s', k', T') :: rest, s, T, h => by
    simp only [List.map_cons, List.lookup] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h; subst h
      have : s = s' := by simpa using hb
      subst this
      exact ⟨k', List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := lookup_stages h
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

/-- Every full-warp butterfly shuffle in `sh` has a stage with its site and lane mask. -/
def partOK (st : List (Nat × Nat × SymTerm)) (sh : List GInstr) : Bool :=
  sh.all fun g => match g.instr with
    | .shfl .bfly _ none _ (.imm k) (.imm 31) _ => st.any fun x => x.1 == g.site && x.2.1 == k.toNat
    | _ => true

theorem stageEnvs_extends {L : Launch 𝕜} {n : Nat} (M₀ : Mem 𝕜) (st : List (Nat × Nat × SymTerm))
    (c : Fin L.nctaid.size) (i : Fin n) :
    EnvExtends L n c i (stageEnvs M₀ st (gridEnvV L n c) i) := by
  intro v hv
  apply stageEnvs_other
  cases v <;> simp [isWarpOf] at hv ⊢

theorem stages_shfl {n : Nat} (M₀ : Mem 𝕜) {st : List (Nat × Nat × SymTerm)} (hwf : stagesWF st = true)
    (E : Fin n → Var → Option (Val 𝕜)) (i : Fin n) (site : Nat) (T : SymTerm)
    (h : (st.map fun x => (x.1, x.2.2)).lookup site = some T) :
    T.evalVal (stageEnvs M₀ st E i) M₀ = stageEnvs M₀ st E i (.warpValue site 1 0) := by
  obtain ⟨k, hk⟩ := lookup_stages h
  exact stage_src M₀ hwf hk E i

theorem stages_part {n : Nat} (M₀ : Mem 𝕜) {st : List (Nat × Nat × SymTerm)} (hwf : stagesWF st = true)
    {sh : List GInstr} (hok : partOK st sh = true) (E : Fin n → Var → Option (Val 𝕜)) :
    ∀ g ∈ sh, ∀ (d : Reg B32) (a : Operand B32) (k : Int) (m : Operand B32),
      g.instr = .shfl .bfly d none a (.imm k) (.imm 31) m →
      ∀ i j : Fin n, j.val = i.val / 32 * 32 + (i.val % 32 ^^^ k.toNat) →
        stageEnvs M₀ st E i (.warpValue g.site 0 0) = stageEnvs M₀ st E j (.warpValue g.site 1 0) := by
  intro g hg d a k m hgi i j hj
  have h := List.all_eq_true.mp hok g hg
  simp only [hgi, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s, k', T⟩, hmem, hs, hk'⟩ := h
  simp only at hs hk'
  subst hs hk'
  rw [stage_part M₀ hwf hmem E i]
  congr 1
  unfold partner
  rw [dif_pos (by rw [← hj]; exact j.isLt)]
  exact Fin.ext hj.symm

end Sol

#print axioms Sol.pathExecD_grid_finalMem
