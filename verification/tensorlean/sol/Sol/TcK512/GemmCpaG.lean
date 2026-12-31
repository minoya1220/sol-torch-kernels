import Sol.TcK512.GemmAddrG

/-! # What the GEMM's copies issue

From the trace and the checker's recorded terms: a copy at place `k` of thread `i` issues one
16-byte copy from `srcN i k` to `dstN i k` (`cpa_issue`), given the valuation's agreement with the
recorded terms (`hcpaV`, the same hypothesis the trace checker takes). -/

namespace Sol.TcK512.GemmAddrG
open Sol.Tc
open Sol.Tc.Poly PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG
  Sol.TcK512.GemmInvG
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- What a 16-byte `cp.async` that steps issues. -/
theorem exec_cpa_inv {L : Launch 𝕜} {tid : Nat} {d : Address B32} {s : Address B64} {o : Operand B32}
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

section Inv
variable {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Nat → Width → Prop} {K : Nat → Option Nat}

/-- What the symbolic rule says of a `cp.async`. -/
theorem symStmtT_cpa_inv {r r₁ : SymRegs} {g : GInstr} {ws : List SymGlobalWrite} {e : Bool}
    {d : Address B32} {s : Address B64} {size : Nat} {o : Operand B32}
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

theorem occIs_uniq {site : Nat} {r : SymRegs} {n m : Nat} (h₁ : OccIs envV M₀ K site r n)
    (h₂ : OccIs envV M₀ K site r m) : n = m := by
  unfold OccIs at h₁ h₂
  split at h₁
  · rename_i hK; rw [hK] at h₂; simp only at h₂; omega
  · rename_i k hK; rw [hK] at h₂; simp only at h₂; rw [h₁] at h₂; simpa using h₂
end Inv

theorem tcCase_cpa {T : TcCfg} {defV : Var → Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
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

theorem pathExecT_cpa {fuel : Nat} {D : ExecCfg} {T : TcCfg} {blk : Dim3} {pss : List ParamSpec}
    {rm : SymTerm → SymTerm} {dec : SymTerm → Option Bool} {pr : PureRegs} {gi : GInstr} {r : PureExecResult}
    {d : Address B32} {s : Address B64} {n : Nat} {ss : Option (Operand B32)}
    (h : pathExecT fuel D T blk pss rm dec pr (.instr gi) = some r) (hgi : gi.instr = .cpAsync d s n ss)
    (hg : gi.guard = none) :
    ∃ m Dt St z, occOf T.K pr gi.site = some m ∧ T.cpa.lookup (gi.site, m) = some (Dt, St, z) := by
  have h1 : isNoRegI gi = false := by simp [isNoRegI, hg, noRegKind, hgi]
  have h2 : isShvI gi = false := by simp [isShvI, hg, hgi]
  have h3 : isTcI gi.instr = true := by simp [isTcI, hgi]
  simp only [pathExecT, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h
  exact tcCase_cpa h hgi hg

/-- The executor's run of a copy: its occurrence and its recorded terms. -/
theorem iex_cpa {pr : PureRegs} {gi : GInstr} {r : PureExecResult} {d : Address B32} {s : Address B64}
    {n : Nat} {ss : Option (Operand B32)} (hie : iex pr gi = some r) (hgi : gi.instr = .cpAsync d s n ss)
    (hg : gi.guard = none) :
    ∃ m Dt St z, occOf K pr gi.site = some m ∧ cpaL.lookup (gi.site, m) = some (Dt, St, z) :=
  pathExecT_cpa (T := TL) hie hgi hg

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · have : (a == x) = false := by simpa using hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem cpaL_entry {key : Nat × Nat} {Dt St : SymTerm} {z : Int} (h : cpaL.lookup key = some (Dt, St, z)) :
    z = 16 ∧ isTidOnlyIntTerm Dt = true ∧ ∀ t, t < 128 →
      (∃ x, evalTidOnly t Dt = some x ∧ 0 ≤ x) ∧
      (∃ p, pev (CT t) St = some p ∧ 0 ≤ (ival Bd p).1 ∧ allDvd 16 p = true) := by
  have hm := lookup_mem h
  have hc := List.all_eq_true.mp cpaLOK_ok _ hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hz, hD⟩, hall⟩ := hc
  refine ⟨hz, hD, fun t ht => ⟨?_, srcOK_of h ht⟩⟩
  have h2 := List.all_eq_true.mp hall t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at h2
  obtain ⟨h3, -⟩ := h2
  revert h3; cases evalTidOnly t Dt <;> simp

theorem size_at {gi : GInstr} (hm : gi ∈ flat body) {d : Address B32} {s : Address B64} {n : Nat}
    {ss : Option (Operand B32)} (h : gi.instr = .cpAsync d s n ss) : n = 16 ∧ ∃ o, ss = some o := by
  have := List.all_eq_true.mp sizeOK_ok gi hm
  rw [h] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  exact ⟨h1, Option.isSome_iff_exists.mp h2⟩

section Issue
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {W_all : Fin 128 → List SymGlobalWrite}

set_option maxRecDepth 20000 in
/-- What a copy issues: the copy from its global address to its shared address, as the checker's
terms value them. -/
theorem cpa_issue {a : Nat → Int} (ha : InB Bd a)
    (hceG : ∀ i : Fin 128, Sol.ConcSound (ceG i.val a) (envV i) M₀) (hcl : L.clustered = false)
    (htid : ∀ i : Fin 128, envV i .tid = some (.int i.val))
    (hcpaV : ∀ (i : Fin 128) key Dt St z, cpaL.lookup key = some (Dt, St, z) →
      Dt.evalVal (envV i) M₀ = envV i (tcVar key.1 10 0 key.2) ∧
      St.evalVal (envV i) M₀ = envV i (tcVar key.1 11 0 key.2) ∧ envV i (tcVar key.1 12 0 key.2) = some (.int z))
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmS k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (i : Fin 128) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
    (gi : GInstr) (rest : List Stmt)
    (hT : TInv L i.val (envV i) M₀ iex decAllG gemmS (W_all i) k (fun _ => True) st)
    (hc : st.cont = .instr gi :: rest) (hkd : Sol.TcK512.GemmPosG.kdOf gi.instr = .cpa)
    (he : exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂) :
    sh₂.inflight = sh₁.inflight ++ [.asyncCopy (srcN a i.val k) (dstN i.val k) 16 16 i.val none] := by
  obtain ⟨s, hSk, hcont, hr, hb, -, -⟩ := hT
  have hsc : s.cont = .instr gi :: rest := hcont ▸ hc
  obtain ⟨-, htab, hmem, -⟩ := head_info hSk hsc
  obtain ⟨d, sA, n, ss, hgi⟩ := Sol.TcK512.GemmCtaG.kd_cpa hkd
  have hg : gi.guard = none := by
    have := List.all_eq_true.mp Sol.TcK512.GemmThreadG.instrsOK_ok gi hmem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this.1
  obtain ⟨rfl, o, rfl⟩ := size_at hmem hgi
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmS_exc k s hSk hx; rw [hsc] at this; cases this
  have hnb : ∀ tgt, gi.instr ≠ .bra tgt := by intro tgt h; rw [hgi] at h; cases h
  obtain ⟨r, hie⟩ : ∃ r, iex s.regs gi = some r := by
    cases hie : iex s.regs gi with
    | some r => exact ⟨r, rfl⟩
    | none =>
      have ht : tstep iex decAllG s = none := by rw [tstep_instr hnex hsc hnb]; simp [tinstr, hie]
      rcases gemmS_end k s hSk ht with h | h
      · rw [hsc] at h; cases h
      · rw [hnex] at h; cases h
  obtain ⟨m, Dt, St, z, hocc, hlk⟩ := iex_cpa hie hgi hg
  obtain ⟨n', hocc', hdst, hsrc, hsz⟩ := symStmtT_cpa_inv (hinstr i k s gi rest r hSk hsc hie) hgi
  have hocc2 := occOf_sound (envV := envV i) (M₀ := M₀) hocc
  have hn : n' = m := occIs_uniq hocc' hocc2
  rw [hn] at hdst hsrc hsz
  obtain ⟨hz, hDt, hev⟩ := cpaL_entry hlk
  subst hz
  obtain ⟨⟨xD, hxD, hxD0⟩, ⟨pS, hpS, hpS0, -⟩⟩ := hev i.val i.isLt
  obtain ⟨hV10, hV11, hV12⟩ := hcpaV i _ _ _ _ hlk
  rw [hgi] at he
  obtain ⟨p, c, q, zz, hp, hcell, hq, hzz, hinf⟩ := exec_cpa_inv he
  have hcp : c = p := by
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
  have hz16 : zz = 16 := by
    have hrd := (SymRegs.DescribesVal.opnd hr hb o).direct
    have hsz' : (s.regs.toSymRegs.opnd o).evalVal (envV i) M₀ = some (.int 16) := hsz.trans hV12
    obtain ⟨hag, -⟩ := hrd _ hsz'
    have := hag.bits_eq
    rw [hzz] at this
    simp only [Val.bits?, Option.some.injEq] at this
    exact this.symm
  subst hz16
  have hkey : ((tabAt k).1.1 - 1, (tabAt k).1.2) = (gi.site, m) := by rw [htab, hocc]; simp
  have hdN : dstN i.val k = c := by
    simp only [dstN, cpaAt, hkey, hlk, hxD, Option.getD_some]; omega
  have hsN : srcN a i.val k = q := by
    simp only [srcN, srcP, cpaAt, hkey, hlk, hpS, Option.getD_some]; omega
  rw [hinf, hdN, hsN]
  rfl
end Issue

end Sol.TcK512.GemmAddrG
