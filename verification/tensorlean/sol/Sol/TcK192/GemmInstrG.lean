import Sol.TcK192.GemmFootG
import Sol.TcK192.GemmLaunchG
import Sol.Tc.SymMono
import Sol.TcK192.GemmCtaVG

/-! # Each instruction's soundness (`hinstr`) -/

namespace Sol.TcK192.GemmInstrG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK192.GemmRunG Sol.TcK192.GemmPosG
  Sol.TcK192.GemmInvG Sol.TcK192.GemmAddrG Sol.TcK192.GemmEnvG Sol.TcK192.GemmFootG Sol.TcK192.GemmIexG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open Sol.Tc.Gemm (body flat)
open Sol.Tc.Poly (pev ival eval InB)

/-- The epilogue's items. -/
def Pep : Var → Bool
  | .warpValue _ p _ => p == 2 || p == 3
  | _ => false

/-- The recorded shuffle, and the stores' value terms free of the epilogue's items. -/
def tabOK : Bool :=
  (shflsL.all fun (s, T) => s == shflSite && match T with | .const 0 => true | _ => false) &&
  stwL.all fun (_, _, V) => Sol.WarpEnv.envFreeT V && !V.mentions Pep

set_option maxRecDepth 100000 in
theorem tabOK_ok : tabOK = true := by decide +kernel

/-- Thread `i`'s global reads: its copies' 16-bit source cells. -/
def R_env (av : Nat → Int) (i : Fin 128) (x : Nat) (w : Width) : Prop :=
  w = .w16 ∧ ∃ q ∈ cpaPos, ∃ c < 8, x = srcN av i.val q + 2 * c


variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {pA pB pC : Nat}

/-- A copy at place `k`: its place is a copy place, and its recorded entry is `cpaAt k`. -/
theorem cpa_place {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmS k = some s)
    (hc : s.cont = .instr gi :: rest) {m : Nat} (hm : occOf K s.regs gi.site = some m)
    (hcp : ∃ d s n o, gi.instr = .cpAsync d s n (some o)) :
    k ∈ cpaPos ∧ cpaAt k = cpaL.lookup (gi.site, m) := by
  obtain ⟨hk, htab, -, hkd⟩ := head_info hs hc
  obtain ⟨d, s', n, o, hi⟩ := hcp
  rw [hi] at hkd
  refine ⟨(Sol.TcK192.GemmThreadG.places_at hk).2.2.1.mp hkd, ?_⟩
  simp only [cpaAt, htab, hm, Option.getD_some, Nat.add_sub_cancel]

/-- The copy's source cells, valued: thread `i`'s source plus `2 j`. -/
theorem cell_val (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC) {k : Nat} {Dt St : SymTerm} {z : Int}
    (he : cpaAt k = some (Dt, St, z)) (i : Fin 128) {j : Nat} (hj : j < 8) :
    z = 16 ∧ (vecCellTerm St ⟨.b, .w16⟩ j).evalVal (envV Lg M₀ c i) M₀ =
        some (.int ((srcN (aOf Lg c) i.val k + 2 * j : Nat) : ℤ)) ∧
      St.evalVal (envV Lg M₀ c i) M₀ = some (.int (srcN (aOf Lg c) i.val k : ℤ)) ∧
      srcN (aOf Lg c) i.val k + 16 < 2 ^ 60 := by
  have he' : cpaL.lookup ((tabAt k).1.1 - 1, (tabAt k).1.2) = some (Dt, St, z) := he
  have ha := Sol.TcK192.GemmLaunchG.inB_ok hF c
  have hce := Sol.TcK192.GemmLaunchG.conc_ok hF M₀ c i
  obtain ⟨hz, hall⟩ := cpa_cell he'
  obtain ⟨p, hp, hp0, hpb, hcell⟩ := hall i.val i.isLt
  have hb := Sol.Tc.Poly.ival_sound ha p
  have hsrc : (srcN (aOf Lg c) i.val k : ℤ) = eval (aOf Lg c) p := by
    simp only [srcN, srcP, he, hp, Option.getD_some]; omega
  have hcv := hcell j hj
  have hvc := Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hcv
  refine ⟨hz, ?_, ?_, ?_⟩
  · rw [evalV_of hce hvc]
    split
    · subst_vars; simp only [Option.some.injEq, Val.int.injEq]; push_cast; omega
    · simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_const, Option.some.injEq, Val.int.injEq]
      push_cast; omega
  · rw [evalV_of hce (Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hp), hsrc]
  · omega

/-- Every global read of the trace is one of thread `i`'s copy cells. -/
theorem foot_sub (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC) (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmS k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ a w, readsFootprint (envV Lg M₀ c i) M₀ r.reads a w → R_env (aOf Lg c) i a w := by
  intro a w ⟨sr, hsr, hg, ha, hw, hal⟩
  obtain ⟨-, hcase⟩ := iex_shape hie (head_info hs hc).2.2.1
  rcases hcase with ⟨hr, -⟩ | ⟨m, Dt, St, z, hocc, hcp, hl, hr, -⟩ | ⟨_, _, _, _, -, hr, -⟩
  · rw [hr] at hsr; cases hsr
  · obtain ⟨hq, hat⟩ := cpa_place hs hc hocc hcp
    rw [← hat] at hl
    rw [hr] at hsr
    simp only [cpaReads, List.mem_map, List.mem_range] at hsr
    obtain ⟨j, hj, rfl⟩ := hsr
    obtain ⟨hz, -, -, -⟩ := cell_val (Lg := Lg) (M₀ := M₀) (c := c) hF hl i (j := 0) (by omega)
    subst hz
    obtain ⟨-, hv, -, -⟩ := cell_val (Lg := Lg) (M₀ := M₀) (c := c) hF hl i (j := j) (by simpa using hj)
    refine ⟨hw.symm, k, hq, j, by simpa using hj, ?_⟩
    rw [hv] at ha
    simp only [Option.some.injEq, Val.int.injEq] at ha
    omega
  · rw [hr] at hsr; cases hsr


/-- The store ranges stay below `2^64`. -/
theorem stv_ok (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC) (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmS k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ b ∈ r.stvBases, ∀ p : Nat, b.addr.evalVal (envV Lg M₀ c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64 := by
  intro b hb p hp _ j hj
  obtain ⟨-, hcase⟩ := iex_shape hie (head_info hs hc).2.2.1
  rcases hcase with ⟨-, hr⟩ | ⟨m, Dt, St, z, hocc, hcp, hl, -, hr⟩ | ⟨t, w, a, vs, hgi, -, hr⟩
  · rw [hr] at hb; cases hb
  · obtain ⟨hq, hat⟩ := cpa_place hs hc hocc hcp
    rw [← hat] at hl
    rw [hr, List.mem_singleton] at hb
    subst hb
    obtain ⟨hz, -, hv, hb60⟩ := cell_val (Lg := Lg) (M₀ := M₀) (c := c) hF hl i (j := 0) (by omega)
    subst hz
    simp only at hp hj
    rw [hv] at hp
    simp only [Option.some.injEq, Val.int.injEq, Nat.cast_inj] at hp
    simp only [Width.bytes] at *
    omega
  · obtain ⟨hlen, hall⟩ := stv_bound hs hc hgi hie b hb
    obtain ⟨q, hq, hq0, hqb⟩ := hall i.val i.isLt
    have ha := Sol.TcK192.GemmLaunchG.inB_ok hF c
    have hbq := Sol.Tc.Poly.ival_sound ha q
    rw [evalV_of (Sol.TcK192.GemmLaunchG.conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hq)] at hp
    simp only [Option.some.injEq, Val.int.injEq] at hp
    have : j * b.width.bytes < 64 := by
      have : j * b.width.bytes ≤ (b.len - 1) * b.width.bytes := Nat.mul_le_mul_right _ (by omega)
      have : (b.len - 1) * b.width.bytes + b.width.bytes = b.len * b.width.bytes := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have : 0 < b.width.bytes := by cases b.width <;> simp [Width.bytes]
      omega
    omega

/-- No `ite` guards. -/
theorem ite_ok (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmS k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ g ∈ r.iteGuards, ∃ b : Bool, g.evalVal (envV Lg M₀ c i) M₀ = some (.int (if b then 1 else 0)) := by
  intro g hg
  rw [(iex_shape hie (head_info hs hc).2.2.1).1] at hg
  cases hg

/-- The reads fit their widths: they are 16-bit. -/
theorem fit_ok (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC) (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16) (i : Fin 128) {k : Nat} {s : TSt}
    {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmS k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ a w, readsFootprint (envV Lg M₀ c i) M₀ r.reads a w → ∀ v, M₀.load a w = some v → v.IntFits w := by
  intro a w hr v hv
  obtain ⟨rfl, -⟩ := foot_sub (Lg := Lg) (M₀ := M₀) (c := c) hF i hs hc hie a w hr
  exact hM16 a v hv


/-! ## The recorded tables, valued -/

theorem hshfl_ok (i : Fin 128) : ∀ site T, DL.shfls.lookup site = some T →
    T.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 1 0) := by
  intro site T h
  have hm := lookup_mem (l := shflsL) h
  have hok := tabOK_ok
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true] at hok
  have := hok.1 _ hm
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨rfl, hT⟩ := this
  rw [envV_shflOp]
  split at hT
  · simp [SymTerm.evalVal]
  · cases hT

theorem hldvT_ok (i : Fin 128) : ∀ site A, TL.ldv.lookup site = some A →
    A.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 2 1) := by
  intro site A h
  have h' : ldvL.lookup site = some A := h
  obtain ⟨-, -, hA, -⟩ := Sol.TcK192.GemmEpiTabG.ldv_entry h'
  rw [envV_epi Lg M₀ c i site 2 1 (by omega), evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hA]
  simp [epiV, h']

theorem hstwT_ok (i : Fin 128) : ∀ site A V, TL.stw.lookup site = some (A, V) →
    A.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 3 1) ∧
      V.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 3 0) := by
  intro site A V h
  have h' : stwL.lookup site = some (A, V) := h
  obtain ⟨-, -, hA, -⟩ := Sol.TcK192.GemmEpiTabG.stw_entry h'
  refine ⟨?_, ?_⟩
  · rw [envV_epi Lg M₀ c i site 3 1 (by omega), evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hA]
    simp [epiV, h']
  · rw [envV_stVal]
    have hok := tabOK_ok
    simp only [tabOK, Bool.and_eq_true, List.all_eq_true] at hok
    have := hok.2 _ (lookup_mem h')
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    have hcg := Sol.WarpEnv.evalVal_congr_P (P := Pep) (e₁ := envV Lg M₀ c i) (e₂ := envP Lg M₀ c i) M₀
      (fun v hv => by
        cases v with
        | warpValue s p m =>
          simp only [Pep, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
          exact envV_P Lg M₀ c i s p m hv
        | _ => rfl) V this.1 this.2
    rw [hcg]
    simp [stwV, h']

theorem henv_ok (i : Fin 128) : EnvExtends Lg Sol.TcK192.GemmLaunchG.E.ntid c i (envV Lg M₀ c i) :=
  fun v hv => envV_nonwarp Lg M₀ c i v hv


/-! ## `hinstr` -/

open Sol.TcK192.GemmLaunchG in
/-- Each instruction of the trace is sound for thread `i`'s valuation, with its reads in thread
`i`'s copy cells. -/
theorem hinstr_ok (hF : LaunchG Lg pA pB pC) (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (i : Fin 128) (k : Nat) (s : TSt) (gi : GInstr) (rest : List Stmt) (r : PureExecResult)
    (hs : gemmS k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    SymStmtT (Lg.cta c.val) i.val (envV Lg M₀ c i) M₀ (R_env (aOf Lg c) i) K s.regs.toSymRegs (.instr gi)
      r.regs.toSymRegs r.writes r.mayExit := by
  have hie' : pathExecT 0 DL TL block ps rmG decAllG s.regs (.instr gi) = some r := hie
  have h := pathExecT_sound (E := E) (L := Lg) (M₀ := M₀) hpsE (launchFits hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide) c i (henv_ok i) (hshfl_ok i)
    (fun _ _ h => by simp [DL] at h) (fun _ _ _ h => by simp [DL] at h)
    (fun key A h => envV_ldmT Lg M₀ c i key A h) (fun key As Bs Cs h => envV_mmaT Lg M₀ c i key As Bs Cs h)
    (fun key Dt St z h => envV_cpaT Lg M₀ c (inB_ok hF c) i (conc_ok hF M₀ c i) key Dt St z h) (hldvT_ok i) (hstwT_ok i)
    (hce_ok hF M₀ c i) (hdec_ok hF M₀ c i) hie' (fit_ok hF hM16 i hs hc hie) (stv_ok hF i hs hc hie) (ite_ok i hs hc hie)
  exact SymStmtT.mono_R (foot_sub hF i hs hc hie) h


/-! ## The start, the writes, and the CTA obligation -/

theorem cta_cluster {L : Launch 𝕜} (n : Nat) : (L.cta n).cluster = L.cluster := by
  unfold Launch.cta; split <;> rfl

theorem hinit_ok (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC) (i : Fin 128) (rf : RegFile 𝕜) :
    (gemmS 0).isSome ∧ (∀ s, gemmS 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV Lg M₀ c i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := (Lg.cta c.val).sharedBase i.val }) := by
  refine ⟨by rw [gemmS_zero]; rfl, fun s hs => ?_⟩
  rw [gemmS_zero] at hs
  cases hs
  refine ⟨rfl, rfl, ?_⟩
  show initPureRegs0.toSymRegs.DescribesVal _ _ _ ∧ initPureRegs0.toSymRegs.BaseReadsVal _ _ _
  rw [PureRegs.toSymRegs_init]
  exact PtxSem.Symbolic.Reconstruct.StepVal.initSymRegs0_init_val
    (fun c' k => by rw [envV_nonwarp Lg M₀ c i _ (by intros; simp)]; rfl)
    (by rw [cta_cluster]; exact hF.cluster) rf

theorem gemmS_none {k : Nat} (hk : 2699 ≤ k) : gemmS k = none := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2698 + (n + 1) := ⟨k - 2699, by omega⟩
  have hnone : ctstep body iex decAllG cEnd = none := by simp [ctstep, gemm_run.2]
  unfold gemmS codedS
  rw [cstepN_add, gemm_run.1, Option.bind_some, cstepN_none hnone]
  rfl

/-- All the trace's global writes. -/
def W_all (_ : Fin 128) : List SymGlobalWrite := (List.range 2699).flatMap (writesAt iex decAllG gemmS)

theorem hW_ok (i : Fin 128) (k : Nat) (sw : SymGlobalWrite) (h : sw ∈ writesAt iex decAllG gemmS k) :
    sw ∈ W_all i := by
  by_cases hk : k < 2699
  · exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, h⟩
  · simp [writesAt, gemmS_none (by omega : 2699 ≤ k)] at h

theorem hWc_ok (i : Fin 128) : ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iex decAllG gemmS k := by
  intro sw h
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
  exact ⟨k, hk⟩


theorem hcl_ok (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC) : (Lg.cta c.val).clustered = false := by
  simp [Launch.clustered, cta_cluster, hF.cluster, Dim3.size]

/-- The GEMM's CTA obligation, for CTA `c` of a fixed launch: nothing left but that global
memory's 16-bit loads fit 16 bits and the copies' sources hold finite bf16 values. -/
def gemmCtaFull (hF : Sol.TcK192.GemmLaunchG.LaunchG Lg pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜))) :=
  gemmCtaV (L := Lg.cta c.val) (R_env := R_env (aOf Lg c)) (W_all := W_all) (hinit_ok hF) (hinstr_ok hF hM16)
    (fun i => Sol.TcK192.GemmLaunchG.hdec_ok hF M₀ c i) hW_ok hWc_ok
    (Sol.TcK192.GemmLaunchG.inB_ok hF c) (fun i => Sol.TcK192.GemmLaunchG.conc_ok hF M₀ c i) (hcl_ok hF) hM16 hMb
    (fun _ q c' hq hc => ⟨rfl, q, hq, c', hc, rfl⟩)

end Sol.TcK192.GemmInstrG
