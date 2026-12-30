import Sol.TcAnyM.EpiDataT
import Sol.TcAnyM.MmaDataT
import Sol.TcAnyM.ShflDataT
import Sol.TcAnyM.CtaSoundT

/-! # The GEMM's CTA obligation for T tiles, with its valuation

What a copy issues (`cpa_issueT`), and `gemmCtaVT`: `gemmCta` for the valuation `envT`, with every
data fact discharged (rows, products, shuffle, shared loads, copies' issue and slots, the epilogue
stores' addresses). What it still takes: the launch is not clustered, global memory's 16-bit loads
fit 16 bits, the copies' sources hold finite bf16 values and are 16-byte aligned, the read footprint,
and the trace simulation's own facts. -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcKS.GemmRunG Sol.TcAnyM
open PtxSem.Symbolic.Reconstruct.TermEquiv
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## What a copy issues, for T tiles -/

/-- What a 16-byte `cp.async` that steps issues. -/
theorem exec_cpa_invT {L : Launch 𝕜} {tid : Nat} {d : Address B32} {s : Address B64} {o : Operand B32}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.cpAsync d s 16 (some o)) th sh = .next th' sh') :
    ∃ p c q z, th.addr? d = some p ∧ L.sharedCell tid false p = some c ∧ th.addr? s = some q ∧
      (th.eval o).bits? .w32 = some z ∧ sh'.inflight = sh.inflight ++ [.asyncCopy q c 16 z.toNat tid none] := by
  simp only [exec, withAddr, withSome, withCell, withInt] at h
  rcases hd : th.addr? d with _ | p <;> simp only [hd] at h
  · cases h
  rcases hc : L.sharedCell tid false p with _ | c <;> simp only [hc] at h
  · cases h
  rcases hs : th.addr? s with _ | q <;> simp only [hs] at h
  · cases h
  rcases ho : (th.eval o).bits? .w32 with _ | z <;> simp only [ho] at h
  · cases h
  refine ⟨p, c, q, z, rfl, hc, rfl, rfl, ?_⟩
  split_ifs at h
  injection h with h1 h2
  rw [← h2]

section InvC
variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat}

/-- What the symbolic rule says of a `cp.async`. -/
theorem symStmtT_cpa_invT {r r₁ : SymRegs} {g : GInstr} {ws : List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
    {e : Bool} {d : Address B32} {s : Address B64} {size : Nat} {o : Operand B32}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e)
    (hg : g.instr = .cpAsync d s size (some o)) :
    ∃ n, OccIs envV M₀ K g.site r n ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? d = some p → envV (tcVar g.site 10 0 n) = some (.int p)) ∧
      (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addr? s = some p → envV (tcVar g.site 11 0 n) = some (.int p)) ∧
      (r.opnd o).evalVal envV M₀ = envV (tcVar g.site 12 0 n) := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ _ _ hntc => cases hS; rw [hg] at hntc; cases hntc
  | instr_cpa hgi hguard hocc hdst hsrc hsz =>
    cases hS; rw [hg] at hgi; cases hgi
    exact ⟨_, hocc, hdst, hsrc, hsz⟩
  | weaken hbase hpost _ ih => exact ih hS
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stshw hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_mma hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_st8 hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS
end InvC

theorem tcCase_cpaT {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {d : Address B32} {s : Address B64} {n : Nat} {ss : Option (Operand B32)}
    (h : tcCase T defV pr gi = some r) (hgi : gi.instr = .cpAsync d s n ss) (hg : gi.guard = none) :
    ∃ m Dt St z, occOf T.K pr gi.site = some m ∧ T.cpa.lookup (gi.site, m) = some (Dt, St, z) := by
  unfold tcCase at h
  rw [hg, hgi] at h
  cases ss with
  | none => simp at h
  | some o =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, ⟨Dt, St, z⟩, hl, -⟩ := h
    exact ⟨m, Dt, St, z, hm, hl⟩

set_option maxRecDepth 20000 in
theorem iex_cpaT {M T0 m : Nat} {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {d : Address B32}
    {s : Address B64} {n : Nat} {ss : Option (Operand B32)} (hie : iexT M T0 m pr gi = some r)
    (hgi : gi.instr = .cpAsync d s n ss) (hg : gi.guard = none) :
    ∃ m' Dt St z, occOf TL.K pr gi.site = some m' ∧ (TLx M).cpa.lookup (gi.site, m') = some (Dt, St, z) := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  unfold iexT iexC at hie
  simp only [pathExecT, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hie
  exact tcCase_cpaT hie hgi hg

/-- Every copy of the body moves 16 bytes, with a source-size operand. -/
def sizeOKT : Bool := (flat body).all fun g => match g.instr with
  | .cpAsync _ _ n ss => n == 16 && ss.isSome | _ => true

theorem sizeOKT_ok : sizeOKT = true := by decide +kernel

theorem size_atT {gi : GInstr} (hm : gi ∈ flat body) {d : Address B32} {s : Address B64} {n : Nat}
    {ss : Option (Operand B32)} (h : gi.instr = .cpAsync d s n ss) : n = 16 ∧ ∃ o, ss = some o := by
  have := List.all_eq_true.mp sizeOKT_ok gi hm
  rw [h] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  exact ⟨h1, Option.isSome_iff_exists.mp h2⟩

/-- The copy table's source sizes: 16. -/
def cpaZOK : Bool := TL.cpa.all fun e => e.2.2.2 == 16

theorem cpaZOK_ok : cpaZOK = true := by decide +kernel

theorem cpa_z16 {M : Nat} {key : Nat × Nat} {Dt St : SymTerm} {z : Int}
    (h : (TLx M).cpa.lookup key = some (Dt, St, z)) : z = 16 := by
  have := genTab_inv (P := fun e : SymTerm × SymTerm × Int => e.2.2 = 16) (fun e he => ?_) (fun v v' hv hs => ?_) h
  · simpa using this
  · have := List.all_eq_true.mp cpaZOK_ok e he
    simpa using this
  · obtain ⟨D, S, zz⟩ := v
    simp only [cpaSh] at hs
    cases hS : shiftS S with
    | none => rw [hS] at hs; cases hs
    | some S' =>
      rw [hS] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      exact hv

section Issue
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

set_option maxRecDepth 20000 in
include hM hT0 hm hT h4 in
/-- What a copy issues (`hcpa`): the copy from its global address `srcQ` to its slot `dstT`. -/
theorem cpa_issueT (hcl : L.clustered = false)
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
      iexT M T0 m s.regs gi = some r →
      SymStmtT L i.val (envT Lg M₀ c M T T0 m i) M₀ (R_env i) TL.K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs
        r.writes r.mayExit)
    (i : Fin 128) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
    (gi : GInstr) (rest : List Stmt)
    (hTi : TInv L i.val (envT Lg M₀ c M T T0 m i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k
      (fun _ => True) st)
    (hc : st.cont = .instr gi :: rest) (hkd : kdOf gi.instr = .cpa)
    (he : exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂) :
    sh₂.inflight = sh₁.inflight ++
      [.asyncCopy (srcQ Lg M₀ c M T i k) (dstT T i k) 16 16 i.val none] := by
  have h9 : 9 ≤ T := by omega
  obtain ⟨s, hSk, hcont, hr, hb, -, -⟩ := hTi
  have hsc : s.cont = .instr gi :: rest := hcont ▸ hc
  obtain ⟨hk, hmem, hkdF⟩ := head_info_T hM hT0 hm hT h4 hSk hsc
  obtain ⟨d, sA, n, ss, hgi⟩ := kd_cpa hkd
  have hg := guard_noneT hM hT0 hm hT h4 hSk hsc
  obtain ⟨rfl, o, rfl⟩ := size_atT hmem hgi
  obtain ⟨r, hie⟩ := iex_someT hM hT0 hm hT h4 hSk hsc (by intro tgt h; rw [hgi] at h; cases h)
  obtain ⟨m', Dt, St, z, hocc, hlk⟩ := iex_cpaT hie hgi hg
  obtain ⟨n', hocc', hdst, hsrc, hsz⟩ := symStmtT_cpa_invT (hinstr i k s gi rest r hSk hsc hie) hgi
  have hocc2 := occOf_sound (envV := envT Lg M₀ c M T T0 m i) (M₀ := M₀) hocc
  have hn : n' = m' := occIs_uniqT hocc' hocc2
  rw [hn] at hdst hsrc hsz
  have hz := cpa_z16 hlk
  subst hz
  obtain ⟨hV10, -, hV12⟩ := envT_cpaT Lg M₀ c M T T0 m i _ _ _ _ hlk
  obtain ⟨-, h11, -⟩ := envT_cpa Lg M₀ c M T T0 m i gi.site m'
  obtain ⟨hDt, -, -, -⟩ := cpaX_P M hlk
  rw [hgi] at he
  obtain ⟨p, cc, q, zz, hp, hcell, hq, hzz, hinf⟩ := exec_cpa_invT he
  have hcp : cc = p := by
    simp only [Launch.sharedCell, hcl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hcell; exact hcell.symm
  subst hcp
  -- the place is a copy place, with its key
  have hkey := key_state hM hT0 hm hT h4 hSk hsc (by rw [hkd]; decide)
  rw [hkd, hocc] at hkey
  have hkdT : kdT T k = .cpa := by
    have := (hkdF .cpa).mpr ⟨by rw [hkd]; rfl, hkd.symm⟩
    unfold kdT; rw [this]; rfl
  obtain ⟨cp, hcpn, hpos⟩ := (cpa_iffT h9 hk).mp hkdT
  subst hpos
  obtain ⟨s', n'', D, S, z', hk', hl', hD⟩ := cp_entry hM h9 h4 hcpn
  rw [hkey] at hk'
  simp only [Option.some.injEq, Prod.mk.injEq] at hk'
  obtain ⟨-, rfl, rfl⟩ := hk'
  rw [hlk] at hl'
  simp only [Option.some.injEq, Prod.mk.injEq] at hl'
  obtain ⟨rfl, rfl, -⟩ := hl'
  -- the shared address
  have hpD : (cc : ℤ) = dstK i.val (keyCp cp) := by
    have h1 := hdst st.th cc hr hb hp
    rw [← hV10, evalVal_of_isTidOnly (envT_tid Lg M₀ c M T T0 m i) hDt, hD i.val i.isLt] at h1
    simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at h1
    exact h1.symm
  have hdN : dstT T i (pos_cp cp) = cc := by
    unfold dstT; rw [keyOfT_cp h9 hcpn]; omega
  -- the global address
  have hsN : srcQ Lg M₀ c M T i (pos_cp cp) = q := by
    have h1 := hsrc st.th q hr hb hq
    rw [h11, hlk, Option.bind_some] at h1
    unfold srcQ
    rw [cnt_cp h9 hcpn]
    unfold srcV cpEnt
    rw [hkey]
    simp only [hlk, Option.bind_some, h1]
    simp
  -- the source size
  have hz16 : zz = 16 := by
    have hrd := (SymRegs.DescribesVal.opnd hr hb o).direct
    have hsz' : (s.regs.toSymRegs.opnd o).evalVal (envT Lg M₀ c M T T0 m i) M₀ = some (.int 16) := hsz.trans hV12
    obtain ⟨hag, -⟩ := hrd _ hsz'
    have := hag.bits_eq
    rw [hzz] at this
    simp only [Val.bits?, Option.some.injEq] at this
    exact this.symm
  subst hz16
  rw [hinf, hdN, hsN]
  rfl
end Issue

/-! ## The CTA obligation with the valuation -/

section CtaV
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {R_env : Fin 128 → Nat → Width → Prop}
  {W_all : Fin 128 → List PtxSem.Symbolic.GridSoundVal.SymGlobalWrite}
  {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
  (hinit : ∀ (i : Fin 128) (rf : RegFile 𝕜),
    (gemmST M T T0 m 0).isSome ∧ (∀ s, gemmST M T T0 m 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
    iexT M T0 m s.regs gi = some r →
    SymStmtT L i.val (envT Lg M₀ c M T T0 m i) M₀ (R_env i) TL.K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs
      r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decS T g = some b →
    g.evalVal (envT Lg M₀ c M T T0 m i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin 128) k sw, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin 128), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k)

include hM hT0 hm hT h4 hinit hinstr hdec hW hWc in
/-- The GEMM's CTA obligation for `T` tiles with its valuation `envT`, every data fact discharged.
What it still takes, besides the trace simulation's own facts: the launch is not clustered; global
memory's 16-bit loads fit 16 bits; the copies' sources hold finite bf16 values (`hMb`) and are
16-byte aligned (`hsal`); and the read footprint (`hR`). -/
def gemmCtaVT (hcl : L.clustered = false)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcV Lg M₀ c M T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hsal : ∀ (o : Fin 128) q, IsCp T q → srcQ Lg M₀ c M T o q % 16 = 0)
    (hR : ∀ (o : Fin 128) q cc, IsCp T q → cc < 8 → R_env o (srcQ Lg M₀ c M T o q + 2 * cc) .w16) :
    CTAAuxSound L (envT Lg M₀ c M T T0 m) M₀ R_env W_all body
      (fun i => trSim hinit gemmST_next (gemmST_end hM hT0 hm hT h4) (gemmST_after hM hT0 hm hT h4)
        (gemmST_exc hM hT0 hm hT h4) hinstr hdec hW hWc i) :=
  gemmCta (src := srcQ Lg M₀ c M T) (dst := dstT T) hM hT0 hm hT h4 hinit hinstr hdec hW hWc hcl
    (fun s σ t₀ ws ht0 g0 k0 ds a hinv hP hgrp hc0 hg q p V hq hp hv =>
      ldm_dataT hM hT0 hm hT h4 hcl (fun _ _ => rfl) (fun _ _ => rfl) hM16 hinstr s σ t₀ ws ht0 g0 k0 ds a hinv hP
        hgrp hc0 hg q p V hq hp hv)
    (fun s σ t₀ ws ht0 g0 k0 d a b cr hinv hP hgrp hc0 hg =>
      mma_dataT hM hT0 hm hT h4 hMb hinstr s σ t₀ ws ht0 g0 k0 d a b cr hinv hP hgrp hc0 hg)
    (fun s σ t₀ ws ht0 g0 k0 d a z _ hP hgrp hc0 hg =>
      shfl_dataT hM hT0 hm hT h4 hinstr s t₀ ws ht0 g0 k0 d a z hP hgrp hc0 hg)
    (fun s i hP hrun gi k hc => shl_dataT hM hT0 hm hT h4 hcl s i hP hrun gi k hc)
    (fun i k st sh₁ th₁ sh₂ gi rest hTi hc hkd he =>
      cpa_issueT hM hT0 hm hT h4 hcl hinstr i k st sh₁ th₁ sh₂ gi rest hTi hc hkd he)
    (fun o q hq => dst_alT (by omega) o hq)
    (fun o q o' q' hq hq' hne => dst_disjT (by omega) o o' hq hq' hne)
    hsal hR
    (fun o q a hq hk h => hstA_okT Lg M₀ c hT0 o q a hq hk h)
    (fun o o' q q' a a' hq hq' hk hk' hne h h' => hstD_okT hM hT0 hm hT h4 Lg M₀ c o o' q q' a a' hq hq' hk hk' hne h h')
end CtaV

end Sol.TcAnyM.ThreadM
