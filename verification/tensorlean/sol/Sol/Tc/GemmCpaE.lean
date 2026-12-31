import Sol.Tc.GemmAddrE
import Sol.Tc.GemmCpaG

/-! # What the GEMM's copies issue, on a launch with partial edge tiles

A copy at place `k` of thread `i` issues one 16-byte copy from `srcN a i k` to `dstN i k` with
source size `szN a i k`: 16 where its row is inside the matrix, 0 past it (`cpa_issue`), given the
valuation's agreement with the recorded terms (`hcpaV`). -/

namespace Sol.Tc.GemmAddrE
open Sol.Tc.Poly PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunE
  Sol.Tc.GemmPosE Sol.Tc.GemmInvE
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.GemmAddrG (exec_cpa_inv symStmtT_cpa_inv occIs_uniq lookup_mem size_at)
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

set_option maxRecDepth 100000 in
theorem tcCaseS_cpa {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {d : Address B32} {s : Address B64} {n : Nat} {ss : Option (Operand B32)}
    (h : tcCaseS TLS defV pr gi = some r) (hgi : gi.instr = .cpAsync d s n ss) (hg : gi.guard = none) :
    ∃ m Dt St Pt o, ss = some o ∧ occOf K pr gi.site = some m ∧ cpaSL.lookup (gi.site, m) = some (Dt, St, Pt) ∧
      symTermEq (pr.opnd o) (selpSz Pt) = true := by
  unfold tcCaseS at h
  rw [hg, hgi] at h
  cases ss with
  | none => simp at h
  | some o =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    have hnone : TLS.cpa.lookup (gi.site, m) = none := by
      rw [show TLS.cpa = cpaL from rfl, cpaL_nil]; rfl
    rw [hnone] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨Dt, St, Pt⟩, hl, h⟩ := h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨m, Dt, St, Pt, o, rfl, hm, hl, hc.2⟩

theorem iex_cpa {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {d : Address B32} {s : Address B64}
    {n : Nat} {ss : Option (Operand B32)} (hie : iex pr gi = some r) (hgi : gi.instr = .cpAsync d s n ss)
    (hg : gi.guard = none) :
    ∃ m Dt St Pt o, ss = some o ∧ occOf K pr gi.site = some m ∧ cpaSL.lookup (gi.site, m) = some (Dt, St, Pt) ∧
      symTermEq (pr.opnd o) (selpSz Pt) = true := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  have hie' : pathExecTS 0 DL TLS block ps rmG decAllE pr (.instr gi) = some r := hie
  simp only [pathExecTS, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hie'
  exact tcCaseS_cpa hie' hgi hg

theorem cpaSL_entry {key : Nat × Nat} {Dt St Pt : SymTerm} (h : cpaSL.lookup key = some (Dt, St, Pt)) :
    isTidOnlyIntTerm Dt = true ∧ (jOf Pt).isSome = true ∧ ∀ t, t < 128 →
      (∃ x, evalTidOnly t Dt = some x ∧ 0 ≤ x) ∧
      (∃ p, pev (CT t) St = some p ∧ 0 ≤ (ival Bd p).1 ∧ allDvd 16 p = true) ∧
      (∀ Q ∈ qsOf Pt, (rowCmp t Q).isSome = true) := by
  have hm := lookup_mem h
  have hc := List.all_eq_true.mp cpaLOK_ok _ hm
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hD, hj⟩, hall⟩ := hc
  refine ⟨hD, hj, fun t ht => ⟨?_, srcOK_of h ht, ?_⟩⟩
  · have h2 := List.all_eq_true.mp hall t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true] at h2
    obtain ⟨⟨h3, -⟩, -⟩ := h2
    revert h3; cases evalTidOnly t Dt <;> simp
  · have h2 := List.all_eq_true.mp hall t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true] at h2
    exact List.all_eq_true.mp h2.2

/-- A row test's value: its comparison's. -/
theorem rowCmp_eval {a : Nat → Int} (ha : InB Bd a) {t : Nat} {Q : SymTerm} {p p' : Poly}
    (h : rowCmp t Q = some (p, p')) : Q.eval (ceG t a) = some (if eval a p < eval a p' then 1 else 0) := by
  unfold rowCmp at h
  split at h
  · rename_i X Y
    have := setp_eval (good_CT t ha) (c := .lt) (t := ⟨.s, .w32⟩) rfl h
    simpa [Cmp.eval] using this
  · cases h

/-- The size test's value: 1 where the copy's row is inside the matrix (`szN = 16`), else 0. -/
theorem sizeTest_eval {a : Nat → Int} (ha : InB Bd a) {t : Nat} (ht : t < 128) {key : Nat × Nat}
    {Dt St Pt : SymTerm} (hl : cpaSL.lookup key = some (Dt, St, Pt)) :
    ∃ p p', ((jOf Pt).bind fun j => ((qsOf Pt)[j]?).bind (rowCmp t)) = some (p, p') ∧
      Pt.eval (ceG t a) = some (if eval a p < eval a p' then 1 else 0) := by
  obtain ⟨-, hj, hall⟩ := cpaSL_entry hl
  obtain ⟨-, -, hQ⟩ := hall t ht
  obtain ⟨j, hjv⟩ := Option.isSome_iff_exists.mp hj
  have hpred : RowTest.predOK (qsOf Pt) j Pt = true := by
    have := List.find?_some hjv; simpa using this
  have hjl : j < (qsOf Pt).length := by
    simp only [RowTest.predOK, Bool.and_eq_true, decide_eq_true_eq] at hpred; exact hpred.1
  -- each carried test's value
  let vs : List Int := (qsOf Pt).map fun Q => match rowCmp t Q with
    | some (p, p') => if eval a p < eval a p' then 1 else 0
    | none => 0
  have hval := RowTest.predOK_sound (env := ceG t a) hpred vs (by simp [vs]) (fun i Q v hq hv => by
      simp only [vs, List.getElem?_map, hq, Option.map_some, Option.some.injEq] at hv
      subst hv
      have hmem : Q ∈ qsOf Pt := List.mem_of_getElem? hq
      obtain ⟨⟨p, p'⟩, hc⟩ := Option.isSome_iff_exists.mp (hQ Q hmem)
      rw [hc]; exact rowCmp_eval ha hc)
    (fun v hv => by
      simp only [vs, List.mem_map] at hv
      obtain ⟨Q, -, rfl⟩ := hv
      split <;> (try split_ifs) <;> simp)
  obtain ⟨⟨p, p'⟩, hc⟩ := Option.isSome_iff_exists.mp (hQ _ (List.getElem_mem hjl))
  refine ⟨p, p', ?_, ?_⟩
  · simp [hjv, List.getElem?_eq_getElem hjl, hc]
  · rw [hval]
    simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl,
      Option.map_some, Option.getD_some, hc]

/-- The size operand's value: the copy's source size. -/
theorem selpSz_val {a : Nat → Int} (ha : InB Bd a) {t : Nat} (ht : t < 128) {key : Nat × Nat}
    {Dt St Pt : SymTerm} (hl : cpaSL.lookup key = some (Dt, St, Pt)) :
    ∃ p p', ((jOf Pt).bind fun j => ((qsOf Pt)[j]?).bind (rowCmp t)) = some (p, p') ∧
      (selpSz Pt).eval (ceG t a) = some (if eval a p < eval a p' then 16 else 0) ∧
      (Pt.eval (ceG t a) = some 0 ∨ Pt.eval (ceG t a) = some 1) := by
  obtain ⟨p, p', hc, hv⟩ := sizeTest_eval ha ht hl
  refine ⟨p, p', hc, ?_, ?_⟩
  · simp only [selpSz, SymTerm.eval, hv, Option.bind_eq_bind, Option.bind_some]
    split_ifs <;> simp_all
  · rw [hv]; split_ifs <;> simp

section Issue
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {W_all : Fin 128 → List SymGlobalWrite} {mv : Fin 128 → Nat}

set_option maxRecDepth 20000 in
/-- What a copy issues: the copy from its global address to its shared address, of source size 16
where its row is inside the matrix and 0 past it, as the checker's terms value them. -/
theorem cpa_issue {a : Nat → Int} (ha : InB Bd a)
    (hceG : ∀ i : Fin 128, Sol.ConcSound (ceG i.val a) (envV i) M₀) (hcl : L.clustered = false)
    (htid : ∀ i : Fin 128, envV i .tid = some (.int i.val))
    (hcpaV : ∀ (i : Fin 128) key Dt St Pt, cpaSL.lookup key = some (Dt, St, Pt) →
      Dt.evalVal (envV i) M₀ = envV i (tcVar key.1 10 0 key.2) ∧
      St.evalVal (envV i) M₀ = envV i (tcVar key.1 11 0 key.2) ∧
      (selpSz Pt).evalVal (envV i) M₀ = envV i (tcVar key.1 12 0 key.2))
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmSV (mv i) k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (i : Fin 128) (hm : mv i < 16) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
    (gi : GInstr) (rest : List Stmt)
    (hT : TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k (fun _ => True) st)
    (hc : st.cont = .instr gi :: rest) (hkd : Sol.Tc.GemmPosG.kdOf gi.instr = .cpa)
    (he : exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂) :
    sh₂.inflight = sh₁.inflight ++ [.asyncCopy (srcN a i.val k) (dstN i.val k) 16 (szN a i.val k) i.val none] := by
  obtain ⟨s, hSk, hcont, hr, hb, -, -⟩ := hT
  have hsc : s.cont = .instr gi :: rest := hcont ▸ hc
  obtain ⟨hkV, htab, hmem, -⟩ := head_info hm hSk hsc
  obtain ⟨d, sA, n, ss, hgi⟩ := Sol.Tc.GemmCtaG.kd_cpa hkd
  have hg : gi.guard = none := by
    have := List.all_eq_true.mp Sol.Tc.GemmThreadG.instrsOK_ok gi hmem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this.1
  obtain ⟨rfl, o, rfl⟩ := size_at hmem hgi
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmSV_exc hm k s hSk hx; rw [hsc] at this; cases this
  have hnb : ∀ tgt, gi.instr ≠ .bra tgt := by intro tgt h; rw [hgi] at h; cases h
  obtain ⟨r, hie⟩ : ∃ r, iex s.regs gi = some r := by
    cases hie : iex s.regs gi with
    | some r => exact ⟨r, rfl⟩
    | none =>
      have ht : tstep iex (decV (mv i)) s = none := by rw [tstep_instr hnex hsc hnb]; simp [tinstr, hie]
      rcases gemmSV_end hm k s hSk ht with h | h
      · rw [hsc] at h; cases h
      · rw [hnex] at h; cases h
  obtain ⟨m, Dt, St, Pt, o', ho', hocc, hlk, -⟩ := iex_cpa hie hgi hg
  cases ho'
  obtain ⟨n', hocc', hdst, hsrc, hsz⟩ := Sol.Tc.GemmAddrG.symStmtT_cpa_inv (hinstr i k s gi rest r hSk hsc hie) hgi
  have hocc2 := occOf_sound (envV := envV i) (M₀ := M₀) hocc
  have hn : n' = m := occIs_uniq hocc' hocc2
  rw [hn] at hdst hsrc hsz
  obtain ⟨hDt, -, hev⟩ := cpaSL_entry hlk
  obtain ⟨⟨xD, hxD, hxD0⟩, ⟨pS, hpS, hpS0, -⟩, -⟩ := hev i.val i.isLt
  obtain ⟨hV10, hV11, hV12⟩ := hcpaV i _ _ _ _ hlk
  obtain ⟨p, p', hcmp, hsel, -⟩ := selpSz_val ha i.isLt hlk
  rw [hgi] at he
  obtain ⟨pp, c, q, zz, hp, hcell, hq, hzz, hinf⟩ := exec_cpa_inv he
  have hcp : c = pp := by
    simp only [Launch.sharedCell, hcl, Bool.not_false, ↓reduceIte, Option.some.injEq] at hcell; exact hcell.symm
  subst hcp
  -- the shared address
  have hpD : (c : ℤ) = xD := by
    have h1 := hdst st.th c hr hb hp
    rw [← hV10, evalVal_of_isTidOnly (htid i) hDt, hxD] at h1
    simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at h1
    exact h1.symm
  have hqS : (q : ℤ) = eval a pS := by
    have h1 := hsrc st.th q hr hb hq
    rw [← hV11, evalV_of (hceG i) (pev_sound (good_CT i.val ha) St hpS)] at h1
    simp only [Option.some.injEq, Val.int.injEq] at h1
    exact h1.symm
  -- the source size
  have hzz' : zz = (if eval a p < eval a p' then 16 else 0) := by
    have hrd := (SymRegs.DescribesVal.opnd hr hb o).direct
    have hsz' : (s.regs.toSymRegs.opnd o).evalVal (envV i) M₀ =
        some (.int (if eval a p < eval a p' then 16 else 0)) := by
      rw [hsz, ← hV12]; exact evalV_of (hceG i) hsel
    obtain ⟨hag, -⟩ := hrd _ hsz'
    have := hag.bits_eq
    rw [hzz] at this
    simp only [Val.bits?, Option.some.injEq] at this
    rw [← this]
  have hkey : ((tabAt 0 k).1.1 - 1, (tabAt 0 k).1.2) = (gi.site, m) := by
    have hkE : k < kE := by
      have := (Sol.Tc.GemmThreadE.places_at' hm hkV).2.2.1.mp (by rw [(head_info hm hSk hsc).2.2.2]; exact hkd)
      exact (Sol.Tc.GemmThreadE.cpa_lt this).2
    rw [← tabAt_pre' (mv i) hkE, htab, hocc]; simp
  have hdN : dstN i.val k = c := by
    simp only [dstN, cpaAt, hkey, hlk, hxD, Option.getD_some]; omega
  have hsN : srcN a i.val k = q := by
    simp only [srcN, srcP, cpaAt, hkey, hlk, hpS, Option.getD_some]; omega
  have hzN : szN a i.val k = zz.toNat := by
    simp only [szN, cpaCmp, cpaAt, hkey, hlk, hcmp, hzz']
    split_ifs <;> rfl
  rw [hinf, hdN, hsN, hzN]
end Issue

end Sol.Tc.GemmAddrE
