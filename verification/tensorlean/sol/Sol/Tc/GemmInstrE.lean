import Sol.Tc.GemmFootE
import Sol.Tc.GemmInstrG

/-! # Each instruction's soundness (`hinstr`), edge launch

As `Sol.Tc.GemmInstrG`, on each thread's own trace. A thread's global reads are its copies' source
cells for the rows inside the matrix: a copy past it reads nothing. -/

namespace Sol.Tc.GemmInstrE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE
  Sol.Tc.GemmInvE Sol.Tc.GemmAddrE Sol.Tc.GemmEnvE Sol.Tc.GemmFootE Sol.Tc.GemmIexE
open Sol.Tc.GemmInvG (cpaPos)
open Sol.Tc.GemmInstrG (Pep tabOK cta_cluster)
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open Sol.Tc.Gemm (body flat)
open Sol.Tc.Poly (pev ival eval InB)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le tabOK_ok)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

/-- Thread `i`'s global reads: its copies' 16-bit source cells, for the rows inside the matrix. -/
def R_env (av : Nat → Int) (i : Fin 128) (x : Nat) (w : Width) : Prop :=
  w = .w16 ∧ ∃ q ∈ cpaPos, szN av i.val q = 16 ∧ ∃ c < 8, x = srcN av i.val q + 2 * c

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {M N pA pB pC : Nat} {mm : Nat}

/-- A copy at place `k`: its place is a copy place, and its recorded entry is `cpaAt k`. -/
theorem cpa_place (hmm : mm < 16) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmSV mm k = some s)
    (hc : s.cont = .instr gi :: rest) {m : Nat} (hm : occOf K s.regs gi.site = some m)
    (hcp : ∃ d s n o, gi.instr = .cpAsync d s n (some o)) :
    k ∈ cpaPos ∧ cpaAt k = cpaSL.lookup (gi.site, m) := by
  obtain ⟨hk, htab, -, hkd⟩ := head_info hmm hs hc
  obtain ⟨d, s', n, o, hi⟩ := hcp
  rw [hi] at hkd
  have hq := (Sol.Tc.GemmThreadE.places_at' hmm hk).2.2.1.mp hkd
  have hkE := cpaPos_lt hq
  refine ⟨hq, ?_⟩
  simp only [cpaAt, ← tabAt_pre' mm hkE, htab, hm, Option.getD_some, Nat.add_sub_cancel]

/-- The copy's source cells, valued: thread `i`'s source plus `2 j`. -/
theorem cell_val (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC) {k : Nat} {Dt St Pt : SymTerm}
    (he : cpaAt k = some (Dt, St, Pt)) (i : Fin 128) {j : Nat} (hj : j < 8) :
    (vecCellTerm St ⟨.b, .w16⟩ j).evalVal (envV Lg M₀ c i) M₀ =
        some (.int ((srcN (aOf Lg c) i.val k + 2 * j : Nat) : ℤ)) ∧
      St.evalVal (envV Lg M₀ c i) M₀ = some (.int (srcN (aOf Lg c) i.val k : ℤ)) ∧
      srcN (aOf Lg c) i.val k + 16 < 2 ^ 60 := by
  have he' : cpaSL.lookup ((tabAt 0 k).1.1 - 1, (tabAt 0 k).1.2) = some (Dt, St, Pt) := he
  have ha := Sol.Tc.GemmLaunchE.inB_ok hF c
  have hce := Sol.Tc.GemmLaunchE.conc_ok hF M₀ c i
  obtain ⟨p, hp, hp0, hpb, hcell⟩ := cpa_cell he' i.val i.isLt
  have hb := Sol.Tc.Poly.ival_sound ha p
  have hsrc : (srcN (aOf Lg c) i.val k : ℤ) = eval (aOf Lg c) p := by
    simp only [srcN, srcP, he, hp, Option.getD_some]; omega
  have hcv := hcell j hj
  have hvc := Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hcv
  refine ⟨?_, ?_, ?_⟩
  · rw [evalV_of hce hvc]
    split
    · subst_vars; simp only [Option.some.injEq, Val.int.injEq]; push_cast; omega
    · simp only [Sol.Tc.Poly.eval_add, Sol.Tc.Poly.eval_const, Option.some.injEq, Val.int.injEq]
      push_cast; omega
  · rw [evalV_of hce (Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hp), hsrc]
  · omega

/-- Every global read of the trace is one of thread `i`'s copy cells. -/
theorem foot_sub (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC) (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hmm : mm < 16) (hs : gemmSV mm k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ a w, readsFootprint (envV Lg M₀ c i) M₀ r.reads a w → R_env (aOf Lg c) i a w := by
  intro a w ⟨sr, hsr, hg, ha, hw, hal⟩
  obtain ⟨-, hcase⟩ := iex_shape hie (head_info hmm hs hc).2.2.1
  rcases hcase with ⟨hr, -⟩ | ⟨m, Dt, St, Pt, hocc, hcp, hl, hr, -⟩ | ⟨_, _, _, _, -, hr, -⟩
  · rw [hr] at hsr; cases hsr
  · obtain ⟨hq, hat⟩ := cpa_place hmm hs hc hocc hcp
    rw [← hat] at hl
    rw [hr] at hsr
    simp only [cpaReadsP, List.mem_map, List.mem_range] at hsr
    obtain ⟨j, hj, rfl⟩ := hsr
    obtain ⟨hv, -, -⟩ := cell_val (Lg := Lg) (M₀ := M₀) (c := c) hF hl i (j := j) hj
    have hsz : szN (aOf Lg c) i.val k = 16 := by
      have hl' : cpaSL.lookup ((tabAt 0 k).1.1 - 1, (tabAt 0 k).1.2) = some (Dt, St, Pt) := hl
      obtain ⟨p, p', hpp, hev⟩ := sizeTest_eval (Sol.Tc.GemmLaunchE.inB_ok hF c) i.isLt hl'
      have hv1 := evalV_of (Sol.Tc.GemmLaunchE.conc_ok hF M₀ c i) hev
      rw [hg] at hv1
      simp only [szN, cpaCmp, hl, hpp]
      split_ifs at hv1 with hlt
      · rw [if_pos hlt]
      · simp at hv1
    refine ⟨hw.symm, k, hq, hsz, j, hj, ?_⟩
    rw [hv] at ha
    simp only [Option.some.injEq, Val.int.injEq] at ha
    omega
  · rw [hr] at hsr; cases hsr

/-- The store ranges stay below `2^64`. -/
theorem stv_ok (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC) (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hmm : mm < 16) (hs : gemmSV mm k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ b ∈ r.stvBases, ∀ p : Nat, b.addr.evalVal (envV Lg M₀ c i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64 := by
  intro b hb p hp _ j hj
  obtain ⟨-, hcase⟩ := iex_shape hie (head_info hmm hs hc).2.2.1
  rcases hcase with ⟨-, hr⟩ | ⟨m, Dt, St, Pt, hocc, hcp, hl, -, hr⟩ | ⟨t, w, a, vs, hgi, -, hr⟩
  · rw [hr] at hb; cases hb
  · obtain ⟨hq, hat⟩ := cpa_place hmm hs hc hocc hcp
    rw [← hat] at hl
    rw [hr, List.mem_singleton] at hb
    subst hb
    obtain ⟨-, hv, hb60⟩ := cell_val (Lg := Lg) (M₀ := M₀) (c := c) hF hl i (j := 0) (by omega)
    simp only at hp hj
    rw [hv] at hp
    simp only [Option.some.injEq, Val.int.injEq, Nat.cast_inj] at hp
    simp only [Width.bytes] at *
    omega
  · obtain ⟨hlen, hall⟩ := stv_bound hmm hs hc hgi hie b hb
    obtain ⟨q, hq, hq0, hqb⟩ := hall i.val i.isLt
    have ha := Sol.Tc.GemmLaunchE.inB_ok hF c
    have hbq := Sol.Tc.Poly.ival_sound ha q
    rw [evalV_of (Sol.Tc.GemmLaunchE.conc_ok hF M₀ c i) (Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hq)] at hp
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
    (hmm : mm < 16) (hs : gemmSV mm k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ g ∈ r.iteGuards, ∃ b : Bool, g.evalVal (envV Lg M₀ c i) M₀ = some (.int (if b then 1 else 0)) := by
  intro g hg
  rw [(iex_shape hie (head_info hmm hs hc).2.2.1).1] at hg
  cases hg

/-- The reads fit their widths: they are 16-bit. -/
theorem fit_ok (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC) (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16) (i : Fin 128) {k : Nat} {s : TSt}
    {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hmm : mm < 16) (hs : gemmSV mm k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    ∀ a w, readsFootprint (envV Lg M₀ c i) M₀ r.reads a w → ∀ v, M₀.load a w = some v → v.IntFits w := by
  intro a w hr v hv
  obtain ⟨rfl, -⟩ := foot_sub (Lg := Lg) (M₀ := M₀) (c := c) hF i hmm hs hc hie a w hr
  exact hM16 a v hv

/-! ## The recorded tables, valued -/

theorem hshfl_ok (i : Fin 128) : ∀ site T, DL.shfls.lookup site = some T →
    T.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 1 0) := by
  intro site T h
  have hm := Sol.Tc.GemmAddrG.lookup_mem (l := shflsL) h
  have hok := tabOK_ok
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true] at hok
  have := hok.1 _ (shflsL_eq ▸ hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨rfl, hT⟩ := this
  rw [envV_shflOp]
  split at hT
  · simp [SymTerm.evalVal]
  · cases hT

theorem hldvT_ok (i : Fin 128) : ∀ site A, TLS.ldv.lookup site = some A →
    A.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 2 1) := by
  intro site A h
  have h' : ldvL.lookup site = some A := h
  obtain ⟨-, -, hA, -⟩ := Sol.Tc.GemmEpiTabG.ldv_entry (ldvL_eq ▸ h')
  rw [envV_epi Lg M₀ c i site 2 1 (by omega), evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hA]
  simp [epiV, h']

theorem hstwT_ok (i : Fin 128) : ∀ site A V, TLS.stw.lookup site = some (A, V) →
    A.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 3 1) ∧
      V.evalVal (envV Lg M₀ c i) M₀ = envV Lg M₀ c i (.warpValue site 3 0) := by
  intro site A V h
  have h' : stwL.lookup site = some (A, V) := h
  obtain ⟨-, -, hA, -⟩ := Sol.Tc.GemmEpiTabG.stw_entry (stwL_eq ▸ h')
  refine ⟨?_, ?_⟩
  · rw [envV_epi Lg M₀ c i site 3 1 (by omega), evalVal_of_isTidOnly (envV_tid Lg M₀ c i) hA]
    simp [epiV, h']
  · rw [envV_stVal]
    have hok := tabOK_ok
    simp only [tabOK, Bool.and_eq_true, List.all_eq_true] at hok
    have := hok.2 _ (Sol.Tc.GemmAddrG.lookup_mem (stwL_eq ▸ h'))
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

theorem henv_ok (i : Fin 128) : EnvExtends Lg Sol.Tc.GemmLaunchG.E.ntid c i (envV Lg M₀ c i) :=
  fun v hv => envV_nonwarp Lg M₀ c i v hv

/-! ## `hinstr` -/

open Sol.Tc.GemmLaunchE Sol.Tc.GemmLaunchG in

/-- Each instruction of a choice's trace is sound for thread `i`'s valuation, with its reads in
thread `i`'s copy cells. -/
theorem hinstr_ok (hF : LaunchE Lg M N pA pB pC) (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (i : Fin 128) (hmm : mm < 16) (k : Nat) (s : TSt) (gi : GInstr) (rest : List Stmt) (r : PureExecResult)
    (hs : gemmSV mm k = some s) (hc : s.cont = .instr gi :: rest) (hie : iex s.regs gi = some r) :
    SymStmtT (Lg.cta c.val) i.val (envV Lg M₀ c i) M₀ (R_env (aOf Lg c) i) K s.regs.toSymRegs (.instr gi)
      r.regs.toSymRegs r.writes r.mayExit := by
  have hie' : pathExecTS 0 DL TLS block ps rmG decAllE s.regs (.instr gi) = some r := hie
  have h := pathExecTS_sound (E := E) (L := Lg) (M₀ := M₀) hpsE (launchFits hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide) c i (henv_ok i) (hshfl_ok i)
    (fun _ _ h => by simp [DL] at h) (fun _ _ _ h => by simp [DL] at h)
    (fun key A h => envV_ldmT Lg M₀ c i key A h) (fun key As Bs Cs h => envV_mmaT Lg M₀ c i key As Bs Cs h)
    (fun key Dt St z h => by
      rw [show TLS.cpa = cpaL from rfl, cpaL_nil] at h; cases h)
    (fun key Dt St Pt h => envV_cpaST Lg M₀ c (inB_ok hF c) i (conc_ok hF M₀ c i) key Dt St Pt h)
    (hldvT_ok i) (hstwT_ok i)
    (hce_ok hF M₀ c i) (decAllE_sound i.isLt (inB_ok hF c) (conc_ok hF M₀ c i)) hie'
    (fit_ok hF hM16 i hmm hs hc hie) (stv_ok hF i hmm hs hc hie) (ite_ok i hmm hs hc hie)
  exact SymStmtT.mono_R (foot_sub hF i hmm hs hc hie) h

/-! ## The start, the writes, and the CTA obligation -/

theorem hinit_ok (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC) (mv : Fin 128 → Nat) (i : Fin 128) (rf : RegFile 𝕜) :
    (gemmSV (mv i) 0).isSome ∧ (∀ s, gemmSV (mv i) 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV Lg M₀ c i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := (Lg.cta c.val).sharedBase i.val }) := by
  refine ⟨by rw [gemmSV_zero]; rfl, fun s hs => ?_⟩
  rw [gemmSV_zero] at hs
  cases hs
  refine ⟨rfl, rfl, ?_⟩
  show initPureRegs0.toSymRegs.DescribesVal _ _ _ ∧ initPureRegs0.toSymRegs.BaseReadsVal _ _ _
  rw [PureRegs.toSymRegs_init]
  exact PtxSem.Symbolic.Reconstruct.StepVal.initSymRegs0_init_val
    (fun c' k => by rw [envV_nonwarp Lg M₀ c i _ (by intros; simp)]; rfl)
    (by rw [cta_cluster]; exact hF.cluster) rf

theorem gemmS_none {m : Nat} (hm : m < 16) {k : Nat} (hk : endV m + 1 ≤ k) : gemmSV m k = none := by
  obtain ⟨n, rfl⟩ : ∃ n, k = endV m + (n + 1) := ⟨k - endV m - 1, by omega⟩
  have hnone : ctstep body iex (decV m) (cEndV m) = none := by simp [ctstep, (runV hm).2]
  unfold gemmSV codedS
  rw [cstepN_add, (runV hm).1, Option.bind_some, cstepN_none hnone]
  rfl

/-- All of thread `i`'s trace's global writes. -/
def W_all (mv : Fin 128 → Nat) (i : Fin 128) : List SymGlobalWrite :=
  (List.range (endV (mv i) + 1)).flatMap (writesAt iex (decV (mv i)) (gemmSV (mv i)))

theorem hW_ok (mv : Fin 128 → Nat) (hmv : ∀ i, mv i < 16) (i : Fin 128) (k : Nat) (sw : SymGlobalWrite)
    (h : sw ∈ writesAt iex (decV (mv i)) (gemmSV (mv i)) k) : sw ∈ W_all mv i := by
  by_cases hk : k < endV (mv i) + 1
  · exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, h⟩
  · simp [writesAt, gemmS_none (hmv i) (by omega : endV (mv i) + 1 ≤ k)] at h

theorem hWc_ok (mv : Fin 128 → Nat) (i : Fin 128) : ∀ sw ∈ W_all mv i, ∃ k, sw ∈ writesAt iex (decV (mv i)) (gemmSV (mv i)) k := by
  intro sw h
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
  exact ⟨k, hk⟩

theorem hcl_ok (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC) : (Lg.cta c.val).clustered = false := by
  simp [Launch.clustered, cta_cluster, hF.cluster, Dim3.size]

/-- Each thread's choice of trace: the four store guards' values for it. -/
def mvL (Lg : Launch 𝕜) (c : Fin Lg.nctaid.size) (i : Fin 128) : Nat := Sol.Tc.GemmRunE.mvOf (aOf Lg c) i.val

/-- The GEMM's CTA obligation, for CTA `c` of a launch with partial edge tiles: nothing left but
that global memory's 16-bit loads fit 16 bits and the copies' sources inside the matrix hold finite
bf16 values. -/
def gemmCtaFull (hF : Sol.Tc.GemmLaunchE.LaunchE Lg M N pA pB pC)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → szN (aOf Lg c) o q = 16 → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜))) :=
  gemmCtaV (L := Lg.cta c.val) (R_env := R_env (aOf Lg c)) (W_all := W_all (mvL Lg c)) (mv := mvL Lg c)
    (fun i => Sol.Tc.GemmRunE.mvOf_lt _ _) (hinit_ok hF (mvL Lg c))
    (fun i k s gi rest r hs hc hie => hinstr_ok hF hM16 i (Sol.Tc.GemmRunE.mvOf_lt _ _) k s gi rest r hs hc hie)
    (fun i => Sol.Tc.GemmLaunchE.hdec_ok hF M₀ c i) (hW_ok (mvL Lg c) (fun i => Sol.Tc.GemmRunE.mvOf_lt _ _))
    (hWc_ok (mvL Lg c))
    (Sol.Tc.GemmLaunchE.inB_ok hF c) (fun i => Sol.Tc.GemmLaunchE.conc_ok hF M₀ c i) (hcl_ok hF) hM16 hMb
    (fun _ q c' hq hsz hc => ⟨rfl, q, hq, hsz, c', hc, rfl⟩)

end Sol.Tc.GemmInstrE
