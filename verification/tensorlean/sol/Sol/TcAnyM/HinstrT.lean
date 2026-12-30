import Sol.TcAnyM.StvPT
import Sol.TcAnyM.CellBoxT
import Sol.Tc.SymMono

/-! # Each instruction's soundness for `T` tiles (`hinstr`)

The recorded tables, valued (`hshfl_okT`, `hldvT_okT`, `hstwT_okT`); every global read is one of
thread `i`'s copy cells (`foot_subT`); the source and store ranges stay below `2^64` (`stv_okT`); so
each instruction of the `T`-tile run is sound for thread `i`'s valuation (`hinstr_okT`). -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc
open Sol.Tc.Gemm (body flat)

set_option linter.unusedSectionVars false

/-- The recorded shuffle: the one site, operand 0. -/
def shflOKT : Bool :=
  shflsL.all fun (s, X) => s == Sol.TcKS.GemmRun.shflSite && match X with | .const 0 => true | _ => false

set_option maxRecDepth 100000 in
theorem shflOKT_ok : shflOKT = true := by decide +kernel

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section Tabs
variable (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T T0 m : Nat)

theorem hshfl_okT (i : Fin 128) : ∀ site X, DL.shfls.lookup site = some X →
    X.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (.warpValue site 1 0) := by
  intro site X h
  have hm := lookup_memQ (l := shflsL) h
  have := List.all_eq_true.mp shflOKT_ok _ hm
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨rfl, hX⟩ := this
  rw [envT_shflOp]
  split at hX
  · simp [SymTerm.evalVal]
  · cases hX

theorem hldvT_okT (i : Fin 128) : ∀ site A, TL.ldv.lookup site = some A →
    A.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (.warpValue site 2 1) := by
  intro site A h
  obtain ⟨-, -, hA, -⟩ := ldv_entryT h
  rw [envT_epi L M₀ c M T T0 m i site 2 1 (by omega), evalVal_of_isTidOnly (envT_tid L M₀ c M T T0 m i) hA]
  simp [epiV, h]

theorem hstwT_okT (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (i : Fin 128) :
    ∀ site A V, (stwExt m (stwOf T0)).lookup site = some (A, V) →
      A.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (.warpValue site 3 1) ∧
      V.evalVal (envT L M₀ c M T T0 m i) M₀ = envT L M₀ c M T T0 m i (.warpValue site 3 0) := by
  intro site A V h
  obtain ⟨V0, h0⟩ := stw_TL hT0 h
  obtain ⟨-, -, hA, -⟩ := stw_entryT h0
  refine ⟨?_, ?_⟩
  · rw [envT_epi L M₀ c M T T0 m i site 3 1 (by omega), evalVal_of_isTidOnly (envT_tid L M₀ c M T T0 m i) hA]
    simp [epiV, h]
  · rw [envT_epi L M₀ c M T T0 m i site 3 0 (by omega)]
    have hq := Sol.TcAnyM.stwExt_QT hT0 h
    have hcg := Sol.WarpEnv.evalVal_congr_P (P := Sol.TcAnyM.PepT) (e₁ := envT L M₀ c M T T0 m i)
      (e₂ := envP L M₀ c M T i) M₀ (fun v hv => by
        cases v with
        | warpValue s p mm =>
          simp only [Sol.TcAnyM.PepT, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
          exact envT_P L M₀ c M T T0 m i s p mm hv
        | _ => rfl) V hq.1 hq.2
    rw [hcg]
    simp [epiV, stwV, h]

theorem henv_okT (i : Fin 128) : EnvExtends L ET.ntid c i (envT L M₀ c M T T0 m i) :=
  fun v hv => envT_nonwarp L M₀ c M T T0 m i v hv

end Tabs

/-! ## The copies at a step -/

def tripOccOK : Bool := tripK.all fun e => decide (e.2.2.2 ≤ 16)

theorem tripOccOK_ok : tripOccOK = true := by decide +kernel

/-- An occurrence in the run's keys is at most 2000. -/
theorem keyF_occ {T k : Nat} (h4 : T ≤ 1000) {kd : Kd} {s n : Nat}
    (h : keyF T k = some (kd, s, some n)) : n ≤ 2000 := by
  unfold keyF at h
  split_ifs at h with h1 h2
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, -, -, -, hx⟩ := h
    simp only [Option.some.injEq] at hx; omega
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, -, -, hn⟩ := h
    have hm := Sol.TcAnyM.lookup_memQ hx
    have := List.all_eq_true.mp tripOccOK_ok _ hm
    simp only [decide_eq_true_eq] at this
    simp only [Option.some.injEq] at hn
    have : (k - 846) / 578 ≤ 1000 := by unfold barLast at h2; omega
    omega
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, -, -, -, hn⟩ := h
    simp only [Option.some.injEq] at hn
    unfold tOcc at hn
    split at hn <;> omega

section Steps
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
include hM hT0 hm hT h4

/-- A copy at step `k`: a copy place, a small occurrence, and its global address the source term. -/
theorem cpa_stepT {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmST M T T0 m k = some s)
    (hc : s.cont = .instr gi :: rest) {n : Nat} {Dt St : SymTerm} {z : Int}
    (hocc : occOf TL.K s.regs gi.site = some n) (hcp : ∃ d s' nn o, gi.instr = .cpAsync d s' nn (some o))
    (hl : (TLx M).cpa.lookup (gi.site, n) = some (Dt, St, z)) :
    IsCp T k ∧ n ≤ 2000 ∧ ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (o : Fin 128),
      srcQ L M₀ c M T o k = (match St.evalVal (gridEnvV L 128 c o) M₀ with | some (.int v) => v.toNat | _ => 0) := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨hk, -, hkdF⟩ := head_info_T hM hT0 hm hT h4 hs hc
  obtain ⟨d, sA, nn, o, hgi⟩ := hcp
  have hkd : kdOf gi.instr = .cpa := by rw [hgi]; rfl
  have hkey := key_state hM hT0 hm hT h4 hs hc (by rw [hkd]; decide)
  rw [hkd, hocc] at hkey
  have hkdT : kdT T k = .cpa := by
    have := (hkdF .cpa).mpr ⟨by rw [hkd]; rfl, hkd.symm⟩
    unfold kdT; rw [this]; rfl
  obtain ⟨cp, hcpn, hpos⟩ := (cpa_iffT h9 hk).mp hkdT
  refine ⟨⟨cp, hcpn, hpos⟩, keyF_occ h4 hkey, fun L M₀ c o' => ?_⟩
  subst hpos
  unfold srcQ
  rw [cnt_cp h9 hcpn]
  unfold srcV cpEnt
  rw [hkey]
  simp only [hl, Option.bind_some]
  rfl

end Steps

theorem pathExecT_instr_dec {D : ExecCfg} {Tc : TcCfg} {b : Dim3} {ps : List ParamSpec} {rm : SymTerm → SymTerm}
    (d₁ d₂ : SymTerm → Option Bool) (pr : PureRegs) (gi : GInstr) :
    pathExecT 0 D Tc b ps rm d₁ pr (.instr gi) = pathExecT 0 D Tc b ps rm d₂ pr (.instr gi) := by
  simp only [pathExecT]

/-- Thread `o`'s global reads: its copies' 16-bit source cells. -/
def R_envT (L : Launch 𝕜) (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (M T : Nat) (o : Fin 128) (x : Nat) (w : Width) :
    Prop :=
  w = .w16 ∧ ∃ q, IsCp T q ∧ ∃ cc < 8, x = srcQ L M₀ c M T o q + 2 * cc

section Launch
variable {L : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin L.nctaid.size} {T pA pB pC Z B9 : Nat}
  (hF : LaunchT L T pA pB pC) (hz : L.nctaid.z ≤ Z) (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
include hF hz h9 hok hM hT0 hm hT h4

/-- A copy at step `k`, valued in thread `i`: its source is `srcQ`, its cells the source plus `2 j`. -/
theorem cpa_cellsT (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) {n : Nat} {Dt St : SymTerm} {z : Int}
    (hocc : occOf TL.K s.regs gi.site = some n) (hcp : ∃ d s' nn o, gi.instr = .cpAsync d s' nn (some o))
    (hl : (TLx M).cpa.lookup (gi.site, n) = some (Dt, St, z)) :
    IsCp T k ∧ St.evalVal (envT L M₀ c M T T0 m i) M₀ = some (.int (srcQ L M₀ c M T i k : ℤ)) ∧
      (srcQ L M₀ c M T i k : ℤ) ≤ Hc + 128 * 2000 ∧
      ∀ j < 8, (vecCellTerm St ⟨.b, .w16⟩ j).evalVal (envT L M₀ c M T T0 m i) M₀ =
        some (.int ((srcQ L M₀ c M T i k : ℤ) + 2 * j)) := by
  obtain ⟨hq, hn, hsrc⟩ := cpa_stepT (𝕜 := 𝕜) hM hT0 hm hT h4 hs hc hocc hcp hl
  obtain ⟨v, hv, h0, h1, -, -, hcell⟩ := cell_valT hF hz h9 hok M₀ c M T0 m i hl (by unfold Nmx; omega)
  obtain ⟨-, -, hmw, hf⟩ := cpaX_P M hl
  have hgr : St.evalVal (gridEnvV L 128 c i) M₀ = some (.int v) := by
    rw [← hv]
    exact (evalVal_noWarp M₀ (fun v hv => envT_nonwarp L M₀ c M T T0 m i v (by
      intro s p mm he; rw [he] at hv; simp [isWarpV] at hv)) hf hmw).symm
  have hsq : (srcQ L M₀ c M T i k : ℤ) = v := by
    rw [hsrc L M₀ c i, hgr]; simp only; omega
  rw [hsq]
  exact ⟨hq, hv, by omega, hcell⟩

/-- Every global read of the run is one of thread `i`'s copy cells. -/
theorem foot_subT (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) (hie : iexT M T0 m s.regs gi = some r) :
    ∀ a w, readsFootprint (envT L M₀ c M T T0 m i) M₀ r.reads a w → R_envT L M₀ c M T i a w := by
  intro a w ⟨sr, hsr, hg, ha, hw, hal⟩
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hc
  obtain ⟨-, hcase⟩ := iex_shapeT hie hmem
  rcases hcase with ⟨hr, -⟩ | ⟨n, Dt, St, z, hocc, hcp, hl, hr, -⟩ | ⟨_, _, _, _, -, hr, -⟩
  · rw [hr] at hsr; cases hsr
  · have hz16 := cpa_z16 hl
    subst hz16
    obtain ⟨hq, -, -, hcell⟩ := cpa_cellsT hF hz h9 hok hM hT0 hm hT h4 (M₀ := M₀) (c := c) i hs hc hocc hcp hl
    rw [hr] at hsr
    simp only [cpaReads, List.mem_map, List.mem_range] at hsr
    obtain ⟨j, hj, rfl⟩ := hsr
    have hj8 : j < 8 := by simpa using hj
    refine ⟨hw.symm, k, hq, j, hj8, ?_⟩
    rw [hcell j hj8] at ha
    simp only [Option.some.injEq, Val.int.injEq] at ha
    omega
  · rw [hr] at hsr; cases hsr

/-- The source and store ranges stay below `2^64`. -/
theorem stv_okT (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) (hie : iexT M T0 m s.regs gi = some r) :
    ∀ b ∈ r.stvBases, ∀ p : Nat, b.addr.evalVal (envT L M₀ c M T T0 m i) M₀ = some (.int p) →
      p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64 := by
  intro b hb p hp _ j hj
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hc
  obtain ⟨-, hcase⟩ := iex_shapeT hie hmem
  rcases hcase with ⟨-, hr⟩ | ⟨n, Dt, St, z, hocc, hcp, hl, -, hr⟩ | ⟨t, w, x, vs, hgi, -, hr⟩
  · rw [hr] at hb; cases hb
  · have hz16 := cpa_z16 hl
    subst hz16
    rw [hr, List.mem_singleton] at hb
    subst hb
    obtain ⟨-, hv, hb0, -⟩ := cpa_cellsT hF hz h9 hok hM hT0 hm hT h4 (M₀ := M₀) (c := c) i hs hc hocc hcp hl
    simp only at hp hj
    rw [hv] at hp
    simp only [Option.some.injEq, Val.int.injEq, Nat.cast_inj] at hp
    subst hp
    simp only [Hc, Width.bytes] at hb0 ⊢
    omega
  · rw [hr, List.mem_singleton] at hb
    subst hb
    obtain ⟨hlen, hall⟩ := Sol.TcAnyM.stvg_addrT hM hT0 hm hT h4 hs hc hgi
    obtain ⟨q, hq, hq0, hqb⟩ := hall i.val i.isLt
    have ha := inB_okT hF c
    have hbq := Sol.Tc.Poly.ival_sound ha q
    rw [evalV_of (conc_okT hF M₀ c M T0 m i) (Sol.Tc.Poly.pev_sound (good_CT i.val ha) _ hq)] at hp
    simp only [Option.some.injEq, Val.int.injEq] at hp
    simp only at hj ⊢
    have : j * t.width.bytes < 64 := by
      have h1 : j * t.width.bytes ≤ (vs.length - 1) * t.width.bytes := Nat.mul_le_mul_right _ (by omega)
      have h2 : (vs.length - 1) * t.width.bytes + t.width.bytes = vs.length * t.width.bytes := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have : 0 < t.width.bytes := by cases t.width <;> simp [Width.bytes]
      omega
    omega

/-- The reads fit their widths: they are 16-bit. -/
theorem fit_okT (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16) (i : Fin 128) {k : Nat} {s : TSt}
    {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) (hie : iexT M T0 m s.regs gi = some r) :
    ∀ a w, readsFootprint (envT L M₀ c M T T0 m i) M₀ r.reads a w → ∀ v, M₀.load a w = some v → v.IntFits w := by
  intro a w hr v hv
  obtain ⟨rfl, -⟩ := foot_subT hF hz h9 hok hM hT0 hm hT h4 i hs hc hie a w hr
  exact hM16 a v hv

/-- No `ite` guards. -/
theorem ite_okT (i : Fin 128) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} {r : PureExecResult}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) (hie : iexT M T0 m s.regs gi = some r) :
    ∀ g ∈ r.iteGuards, ∃ b : Bool, g.evalVal (envT L M₀ c M T T0 m i) M₀ = some (.int (if b then 1 else 0)) := by
  intro g hg
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hc
  rw [(iex_shapeT hie hmem).1] at hg
  cases hg

set_option maxRecDepth 20000 in
/-- Each instruction of the `T`-tile run is sound for thread `i`'s valuation, its reads in thread `i`'s
copy cells. -/
theorem hinstr_okT (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (i : Fin 128) (k : Nat) (s : TSt) (gi : GInstr) (rest : List Stmt) (r : PureExecResult)
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest) (hie : iexT M T0 m s.regs gi = some r) :
    SymStmtT (L.cta c.val) i.val (envT L M₀ c M T T0 m i) M₀ (R_envT L M₀ c M T i) TL.K s.regs.toSymRegs
      (.instr gi) r.regs.toSymRegs r.writes r.mayExit := by
  have hie' : pathExecT 0 DL (TLy M (stwExt m (stwOf T0))) Sol.TcKS.GemmRun.block Sol.TcKS.GemmRun.ps rmG
      (decS T) s.regs (.instr gi) = some r := by
    rw [pathExecT_instr_dec (decS T) (decS 16)]; exact hie
  have h := pathExecT_sound (E := ET) (L := L) (M₀ := M₀) (T := TLy M (stwExt m (stwOf T0))) hpsET (launchFitsT hF) hF.cluster
    (by decide) (by decide) (by decide) (by decide) c i (henv_okT L M₀ c M T T0 m i)
    (hshfl_okT L M₀ c M T T0 m i)
    (fun _ _ h => by simp [DL] at h) (fun _ _ _ h => by simp [DL] at h)
    (fun key A h => envT_ldmT L M₀ c M T T0 m i key A h)
    (fun key As Bs Cs h => envT_mmaT L M₀ c M T T0 m i key As Bs Cs h)
    (fun key Dt St z h => envT_cpaT L M₀ c M T T0 m i key Dt St z h)
    (hldvT_okT L M₀ c M T T0 m i) (hstwT_okT L M₀ c M T T0 m hT0 i)
    (hce_okT hF M₀ c M T0 m i) (hdec_okT hF M₀ c M T0 m i) hie'
    (fit_okT hF hz h9 hok hM hT0 hm hT h4 hM16 i hs hc hie) (stv_okT hF hz h9 hok hM hT0 hm hT h4 i hs hc hie)
    (ite_okT hF hz h9 hok hM hT0 hm hT h4 i hs hc hie)
  exact SymStmtT.mono_R (foot_subT hF hz h9 hok hM hT0 hm hT h4 i hs hc hie) h

/-- The copies' global sources are 16-byte aligned (`hsal`). -/
theorem hsal_okT (o : Fin 128) (q : Nat) (hq : IsCp T q) : srcQ L M₀ c M T o q % 16 = 0 := by
  have h9' : 9 ≤ T := by omega
  obtain ⟨cp, hcpn, rfl⟩ := hq
  obtain ⟨s', n, D, S, z, hk, hl, -⟩ := cp_entry hM h9' h4 hcpn
  have hn := keyF_occ h4 hk
  obtain ⟨v, hv, h0, -, h16, -, -⟩ := cell_valT hF hz h9 hok M₀ c M T0 m o hl (by unfold Nmx; omega)
  obtain ⟨-, -, hmw, hf⟩ := cpaX_P M hl
  have hgr : S.evalVal (gridEnvV L 128 c o) M₀ = some (.int v) := by
    rw [← hv]
    exact (evalVal_noWarp M₀ (fun v hv => envT_nonwarp L M₀ c M T T0 m o v (by
      intro s p mm he; rw [he] at hv; simp [isWarpV] at hv)) hf hmw).symm
  unfold srcQ
  rw [cnt_cp h9' hcpn]
  unfold srcV cpEnt
  rw [hk]
  simp only [hl, Option.bind_some, hgr]
  omega

end Launch

end Sol.TcAnyM.ThreadM
