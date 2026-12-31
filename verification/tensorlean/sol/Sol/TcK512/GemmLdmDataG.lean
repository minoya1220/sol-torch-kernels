import Sol.TcK512.GemmEnvG
import Sol.TcK512.GemmCpaG

/-! # The `ldmatrix` data fact

A lane's occurrence and place (`lane_ld`, `occ_same`), and `ldm_data`: at a warp's `ldmatrix`, each
lane's row items in the valuation are the rows the warp reads, which hold the global values the
table's copies brought (`ld_holds`). -/

namespace Sol.TcK512.GemmEnvG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG
  Sol.TcK512.GemmInvG Sol.TcK512.GemmAddrG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- An integer agrees with a value in at most one way. -/
theorem agree_int_inj {w : Width} {a b : ℤ} {v : Val 𝕜} (ha : Val.Agree w (.int a) v)
    (hb : Val.Agree w (.int b) v) : a = b := by
  cases ha with
  | refl => cases hb with
    | refl => rfl
  | intPair w h hw hl hh ha' hb' =>
    cases hb with
    | intPair _ h' hw' hl' hh' ha'' hb'' =>
      rw [hw] at hw'; cases hw'
      have e1 := agree_int_inj hl hl'
      have e2 := agree_int_inj hh hh'
      subst e1; subst e2; rfl

/-- Two descriptions of one register file give a site one occurrence. -/
theorem occ_same {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {K : Nat → Option Nat} {site : Nat}
    {r r' : SymRegs} {rf : RegFile 𝕜} (hr : r.DescribesVal envV M₀ rf) (hr' : r'.DescribesVal envV M₀ rf)
    {n n' : Nat} (h : OccIs envV M₀ K site r n) (h' : OccIs envV M₀ K site r' n') : n = n' := by
  unfold OccIs at h h'
  split at h
  · rename_i hK; rw [hK] at h'; simp only at h'; omega
  · rename_i k hK
    rw [hK] at h'; simp only at h'
    obtain ⟨a1, -⟩ := (hr B32 k).direct _ h
    obtain ⟨a2, -⟩ := (hr' B32 k).direct _ h'
    have := agree_int_inj a1 a2
    omega

theorem tcCase_ldm {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {tr : Bool} {ds : List (Reg B32)} {a : Address B32}
    (h : tcCase T defV pr gi = some r) (hgi : gi.instr = .ldmatrix tr ds a) (hg : gi.guard = none) :
    ∃ m A, occOf T.K pr gi.site = some m ∧ T.ldm.lookup (gi.site, m) = some A := by
  unfold tcCase at h
  rw [hg, hgi] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, A, hl, -⟩ := h
  exact ⟨m, A, hm, hl⟩

theorem iex_ldm {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {tr : Bool} {ds : List (Reg B32)}
    {a : Address B32} (hie : iex pr gi = some r) (hgi : gi.instr = .ldmatrix tr ds a) (hg : gi.guard = none) :
    ∃ m A, occOf K pr gi.site = some m ∧ ldmL.lookup (gi.site, m) = some A := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  have hie' : pathExecT 0 DL TL block ps rmG decAllG pr (.instr gi) = some r := hie
  simp only [pathExecT, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hie'
  exact tcCase_ldm (T := TL) hie' hgi hg

/-- An instruction place of the trace has a result from the executor. -/
theorem iex_some {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hS : gemmS k = some s)
    (hc : s.cont = .instr gi :: rest) (hnb : ∀ tgt, gi.instr ≠ .bra tgt) : ∃ r, iex s.regs gi = some r := by
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmS_exc k s hS hx; rw [hc] at this; cases this
  cases hie : iex s.regs gi with
  | some r => exact ⟨r, rfl⟩
  | none =>
    have ht : tstep iex decAllG s = none := by rw [tstep_instr hnex hc hnb]; simp [tinstr, hie]
    rcases gemmS_end k s hS ht with h | h
    · rw [hc] at h; cases h
    · rw [hnex] at h; cases h

/-- A trace place's instruction is unguarded. -/
theorem guard_none {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hS : gemmS k = some s)
    (hc : s.cont = .instr gi :: rest) : gi.guard = none := by
  obtain ⟨-, -, hmem, -⟩ := head_info hS hc
  have := List.all_eq_true.mp Sol.TcK512.GemmThreadG.instrsOK_ok gi hmem
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this.1

/-- A site's `ldmatrix` places lie in distinct phases. -/
def ldSitePhOK : Bool := (ldmPosL.map fun k => ((keyAt k).1, ph k)).Nodup

theorem ldSitePhOK_ok : ldSitePhOK = true := by decide +kernel

theorem ld_pos {k : Nat} (hk : k < 5588) (hd : kdAt k = .ldm) : k ∈ ldmPosL := by
  have go : ∀ a b, ldPosR a b = true → a ≤ k → k < b → k ∈ ldmPosL := by
    intro a b h h1 h2
    have := List.all_eq_true.mp h k (Sol.TcK512.GemmAddrG.mem_drop_range h1 h2)
    rw [hd] at this
    simpa using this
  by_cases h0 : k < 1000
  · exact go 0 1000 ldPos_0 (by omega) h0
  by_cases h1 : k < 2000
  · exact go 1000 2000 ldPos_1 (by omega) h1
  by_cases h2 : k < 3000
  · exact go 2000 3000 ldPos_2 (by omega) h2
  by_cases h3 : k < 4000
  · exact go 3000 4000 ldPos_3 (by omega) h3
  by_cases h4 : k < 5000
  · exact go 4000 5000 ldPos_4 (by omega) h4
  · exact go 5000 5588 ldPos_5 (by omega) hk

theorem ld_uniq {k k' : Nat} (hk : k ∈ ldmPosL) (hk' : k' ∈ ldmPosL) (hs : (keyAt k).1 = (keyAt k').1)
    (hp : ph k = ph k') : k = k' := by
  have hnd := ldSitePhOK_ok
  simp only [ldSitePhOK, decide_eq_true_eq] at hnd
  have := List.inj_on_of_nodup_map hnd hk hk'
  exact this (by rw [hs, hp])

section Lane
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat}

/-- A thread at an instruction stands at its invariant's place in the trace. -/
theorem tinv_at {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L (envV Lg M₀ c) M₀ W_all src dst ths loc ks δ p) (t : Fin 128) {g : GInstr} {k : List Stmt}
    (hc : (ths t).cont = .instr g :: k) :
    TInv L t.val (envV Lg M₀ c t) M₀ iex decAllG gemmS (W_all t) (ks t) (fun _ => True) (ths t) := by
  rcases hG.pos t with ⟨-, h0⟩ | hT
  · rw [hc] at h0
    have hb : body = .instr g := (List.cons.inj h0).1.symm
    have := Sol.TcK512.GemmInvG.body_tag
    rw [hb] at this
    cases this
  · exact hT

set_option maxRecDepth 20000 in
/-- A running thread at an `ldmatrix`: its place is an `ldmatrix` place of the phase, keyed by the
instruction's site and its occurrence there. -/
theorem lane_ld {ths : Fin 128 → SThread 𝕜} {loc : CTALocal 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    (hG : GInv L (envV Lg M₀ c) M₀ W_all src dst ths loc ks δ p) (t : Fin 128) {g : GInstr} {k : List Stmt}
    {ds : List (Reg B32)} {a : Address B32}
    (hc : (ths t).cont = .instr g :: k) (hrun : (ths t).th.status = .running)
    (hg : g.instr = .ldmatrix false ds a) :
    ∃ st0 n0 r0, gemmS (ks t) = some st0 ∧ st0.cont = .instr g :: k ∧
      st0.regs.toSymRegs.DescribesVal (envV Lg M₀ c t) M₀ (ths t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c t) M₀ (ths t).th ∧
      ks t ∈ ldmPosL ∧ ph (ks t) = p ∧ keyAt (ks t) = (g.site, n0) ∧
      OccIs (envV Lg M₀ c t) M₀ K g.site st0.regs.toSymRegs n0 ∧ iex st0.regs g = some r0 := by
  obtain ⟨st0, hS0, hcont, hr0, hb0, -, -⟩ := tinv_at hG t hc
  have hsc : st0.cont = .instr g :: k := by rw [← hcont, hc]
  obtain ⟨hk, htab, -, hkd⟩ := head_info hS0 hsc
  have hkd' : kdAt (ks t) = .ldm := by rw [hkd, hg]; rfl
  have hnb : ∀ tgt, g.instr ≠ .bra tgt := by intro tgt h; rw [hg] at h; cases h
  obtain ⟨r0, hie⟩ := iex_some hS0 hsc hnb
  obtain ⟨n0, A, hocc, -⟩ := iex_ldm hie hg (guard_none hS0 hsc)
  have hph : ph (ks t) = p := by
    rcases hG.stand t with ⟨hph, -, -⟩ | ⟨-, -, hbar⟩
    · exact hph
    · rw [hrun] at hbar; cases hbar
  refine ⟨st0, n0, r0, hS0, hsc, hr0, hb0, ld_pos hk hkd', hph, ?_, occOf_sound hocc, hie⟩
  simp only [keyAt, htab, hocc, Option.getD_some, Nat.add_sub_cancel]
end Lane

section Ldm
variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {W_all : Fin 128 → List SymGlobalWrite}
  {R_env : Fin 128 → Nat → Width → Prop}

set_option maxRecDepth 20000 in
/-- The `ldmatrix` data fact: each lane's row items are the rows the warp reads. -/
theorem ldm_data (hcl : L.clustered = false)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmS k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV Lg M₀ c i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (s : SCTAConfig 𝕜 128) (σ : Fin 128 → Nat × (SymGlobalWrite → Prop))
    (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ht0 : t₀ < 128) (g0 : GInstr) (k0 : List Stmt)
    (ds : List (Reg B32)) (a : Address B32)
    (hinv : ∀ i, TInv L i.val (envV Lg M₀ c i) M₀ iex decAllG gemmS (W_all i) (σ i).1 (σ i).2 (s.threads i))
    (hP : PInv L (envV Lg M₀ c) M₀ W_all (fun o q => srcN (aOf Lg c) o.val q) (fun o q => dstN o.val q) s.threads
      s.sh.toCTALocal)
    (hgrp : group s.laneState t₀ = .ok (some ws))
    (hc0 : (s.threads ⟨t₀, ht0⟩).cont = .instr g0 :: k0) (hg : g0.instr = .ldmatrix false ds a)
    (q p : Nat → Nat) (V : Nat → Nat → Val 𝕜)
    (hq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → (s.threads t).th.addr? a = some (q (t.val % 32)))
    (hp : ∀ j, j < 32 → L.sharedCell (t₀ / 32 * 32 + j) false (q j) = some (p j))
    (hv : ∀ j, j < 32 → ∀ c, c < 8 → s.sh.shared.load (p j + 2 * c) .w16 = some (V j c)) :
    ∀ i : Fin 128, i.val / 32 = t₀ / 32 → ∀ s0, gemmS (σ i).1 = some s0 →
      ∀ m, OccIs (envV Lg M₀ c i) M₀ K g0.site s0.regs.toSymRegs m →
      ∀ j v, ((List.range 4).map (ldx4Val V (i.val % 32)))[j]? = some v →
      ∀ u, envV Lg M₀ c i (tcVar g0.site 4 j m) = some u → Val.Agree .w32 u v ∧ u.IntFits .w32 := by
  intro i hi s0 hs0 m hocc j v hjv u hu
  obtain ⟨ks, δ, pph, hG⟩ := hP
  have huq : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∀ g k, (s.threads t).cont = .instr g :: k →
      g.site = g0.site → g = g0 :=
    fun t _ g k hc hs => cta_uniq L (envV Lg M₀ c) M₀ W_all _ _ ⟨ks, δ, pph, hG⟩ t ⟨t₀, ht0⟩ g k g0 k0 hc hc0 hs
  have hkind : isLdmMma g0.instr = true := by rw [hg]; rfl
  obtain ⟨W, -, -, hWt⟩ := warp_lanes (by omega) hgrp ht0 hc0 hkind huq
  -- the lanes' common place
  have hlane : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ kt st0 n0 r0, (s.threads t).cont = .instr g0 :: kt ∧
      gemmS (ks t) = some st0 ∧ st0.cont = .instr g0 :: kt ∧
      st0.regs.toSymRegs.DescribesVal (envV Lg M₀ c t) M₀ (s.threads t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c t) M₀ (s.threads t).th ∧
      ks t ∈ ldmPosL ∧ ph (ks t) = pph ∧ keyAt (ks t) = (g0.site, n0) ∧
      OccIs (envV Lg M₀ c t) M₀ K g0.site st0.regs.toSymRegs n0 ∧ iex st0.regs g0 = some r0 := by
    intro t ht
    obtain ⟨-, ⟨kt, hct⟩, hrun⟩ := hWt t ht
    obtain ⟨st0, n0, r0, h⟩ := lane_ld hG t hct hrun hg
    exact ⟨kt, st0, n0, r0, hct, h⟩
  obtain ⟨_, st₀, n₀, r₀, _, hS₀, _, _, _, hk₀, hph₀, hkey₀, _, _⟩ := hlane ⟨t₀, ht0⟩ rfl
  set kst := ks ⟨t₀, ht0⟩ with hkst
  have hsame : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ks t = kst := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, hk, hph, hkey, _, _⟩ := hlane t ht
    exact ld_uniq hk hk₀ (by rw [hkey, hkey₀]) (by rw [hph, hph₀])
  -- every lane's occurrence is the place's
  have hocc_lane : ∀ t : Fin 128, t.val / 32 = t₀ / 32 → ∃ kt st0 r0, (s.threads t).cont = .instr g0 :: kt ∧
      gemmS kst = some st0 ∧ st0.cont = .instr g0 :: kt ∧
      st0.regs.toSymRegs.DescribesVal (envV Lg M₀ c t) M₀ (s.threads t).th.regs ∧
      st0.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c t) M₀ (s.threads t).th ∧
      OccIs (envV Lg M₀ c t) M₀ K g0.site st0.regs.toSymRegs n₀ ∧ iex st0.regs g0 = some r0 := by
    intro t ht
    obtain ⟨kt, st0, n0, r0, hct, hS0, hsc, hr0, hb0, -, -, hkey, hocc0, hie⟩ := hlane t ht
    rw [hsame t ht] at hS0 hkey
    rw [hkey₀] at hkey
    have hn : n0 = n₀ := (Prod.mk.inj hkey).2.symm
    subst hn
    exact ⟨kt, st0, r0, hct, hS0, hsc, hr0, hb0, hocc0, hie⟩
  -- lane `i`'s occurrence
  have hm : m = n₀ := by
    obtain ⟨-, st0, -, -, hS0, -, hr0, -, hocc0, -⟩ := hocc_lane i hi
    obtain ⟨s0', hs0', -, hr', -, -, -⟩ := hinv i
    rw [hs0] at hs0'; cases hs0'
    exact occ_same hr' hr0 hocc hocc0
  subst hm
  -- the place index
  obtain ⟨pi, hpi, hpik⟩ : ∃ pi, pi < 132 ∧ ldmPosL.getD pi 0 = kst := by
    obtain ⟨pi, hpi, he⟩ := List.getElem_of_mem hk₀
    refine ⟨pi, by have : ldmPosL.length = 132 := rfl; omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some, he]
  have hidx : ldIdx g0.site m = pi := by
    have := List.all_eq_true.mp ldIdxOK_ok pi (List.mem_range.mpr hpi)
    simp only [beq_iff_eq, hpik, hkey₀] at this
    exact this
  have hphp : ph (ldmPosL.getD pi 0) = pph := by rw [hpik]; exact hph₀
  -- the rows: lane `jj`'s row holds the copy's global values
  have hrow : ∀ jj, jj < 32 → ∀ cc, cc < 8 → rowV (aOf Lg c) M₀ pi (i.val / 32) jj cc = V jj cc ∧
      (V jj cc).IntFits .w16 := by
    intro jj hjj cc hcc
    have htl : t₀ / 32 * 32 + jj < 128 := by omega
    set t : Fin 128 := ⟨t₀ / 32 * 32 + jj, htl⟩ with ht
    have htw : t.val / 32 = t₀ / 32 := by simp only [ht]; omega
    have htm : t.val % 32 = jj := by simp only [ht]; omega
    obtain ⟨kt, st0, r0, -, hS0, hsc, hr0, hb0, hocc0, hie⟩ := hocc_lane t htw
    obtain ⟨-, -, -, n', hocc', haddr, -⟩ := symStmtT_ldm_inv (hinstr t kst st0 g0 kt r0 hS0 hsc hie) hg
    have hn' : n' = m := occIs_uniq hocc' hocc0
    subst hn'
    have hqa := haddr (s.threads t).th (q jj) hr0 hb0 (by rw [hq t htw, htm])
    -- the row address is the table's
    have hkey' : keyAt (ldmPosL.getD pi 0) = (g0.site, n') := by rw [hpik, hkey₀]
    obtain ⟨A, hA⟩ : ∃ A, ldmL.lookup (g0.site, n') = some A := by
      obtain ⟨m1, A, hm1, hl1⟩ := iex_ldm hie hg (guard_none hS0 hsc)
      have : m1 = n' := occIs_uniq (occOf_sound (envV := envV Lg M₀ c t) (M₀ := M₀) hm1) hocc0
      subst this
      exact ⟨A, hl1⟩
    have hAc := List.all_eq_true.mp ldmLOK_ok _ (lookup_mem hA)
    simp only [Bool.and_eq_true, List.all_eq_true] at hAc
    have hAt := hAc.2 t.val (List.mem_range.mpr t.isLt)
    obtain ⟨x, hx, hx0⟩ : ∃ x, evalTidOnly t.val A = some x ∧ 0 ≤ x := by
      revert hAt; cases evalTidOnly t.val A <;> simp
    rw [envV_ldmAddr, hA, Option.bind_some, hx, Option.map_some, Option.some.injEq, Val.int.injEq] at hqa
    have hla : ldAddr (ldmPosL.getD pi 0) t.val = q jj := by
      simp only [ldAddr, hkey', hA, hx, Option.getD_some]; omega
    obtain ⟨hd, hch⟩ := ld_holds hG hpi t.isLt hphp
    have hpj : p jj = q jj := by
      have := hp jj hjj
      simp only [Launch.sharedCell, hcl, Bool.not_false, ↓reduceIte, Option.some.injEq] at this
      exact this.symm
    have h1 := hv jj hjj cc hcc
    rw [hpj, ← hla, ← hd, show s.sh.shared = s.sh.toCTALocal.shared from rfl, hch cc hcc] at h1
    simp only [rowV]
    have hit : i.val / 32 * 32 + jj = t.val := by show i.val / 32 * 32 + jj = t₀ / 32 * 32 + jj; rw [hi]
    rw [hit, h1, Option.getD_some]
    exact ⟨rfl, hM16 _ _ h1⟩
  -- the items
  have hj : j < 4 := by
    have := (List.getElem?_eq_some_iff.mp hjv).1; simpa using this
  have hvj : v = ldx4Val V (i.val % 32) j := by
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hjv
    exact hjv.symm
  rw [envV_ldm Lg M₀ c i _ j m (by omega), Option.some.injEq] at hu
  subst hu; subst hvj
  have hl := Nat.mod_lt i.val (show 32 > 0 by omega)
  have heq : ldmV (aOf Lg c) M₀ i.val g0.site j m = ldx4Val V (i.val % 32) j := by
    simp only [ldmV, ldx4Val, hidx]
    rw [(hrow _ (by omega) _ (by omega)).1, (hrow _ (by omega) _ (by omega)).1]
  rw [heq]
  exact ⟨.refl _ _, ⟨.w16, rfl, (hrow _ (by omega) _ (by omega)).2, (hrow _ (by omega) _ (by omega)).2⟩⟩
end Ldm

end Sol.TcK512.GemmEnvG
