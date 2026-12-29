import Sol.TcK512.GemmWarpG
import Sol.Tc.StCell

/-! # The epilogue's stores keep their cells

A thread step keeps `EpiOK`: an epilogue store (`st.shared.b64`) leaves its 64-bit cell at the
address and with the value the valuation gives it, and moves no other store's cell, given that the
valuation's store addresses are 8-aligned and 8 bytes apart (`epi_thread`). -/

namespace Sol.TcK512.GemmEpiG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG Sol.TcK512.GemmInvG Sol.TcK512.GemmThreadG Sol.Tc.MemWin
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem symStmtT_stshw_inv {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {K : Nat → Option Nat} {r r₁ : SymRegs} {g : GInstr}
    {ws : List SymGlobalWrite} {e : Bool}
    {t : ITy} {w : Width} {a : Address Space.shared.addrTy} {v : Operand (.bits w)}
    (hs : SymStmtT L tid envV M₀ R_env K r (.instr g) r₁ ws e) (hg : g.instr = .st .shared t w a v) :
    (∀ (th : Thread 𝕜) (p : Nat), r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? .shared a = some p → envV (.warpValue g.site 3 1) = some (.int p)) ∧
      (r.opnd v).evalVal envV M₀ = envV (.warpValue g.site 3 0) := by
  generalize hS : Stmt.instr g = S at hs
  induction hs with
  | instr_pure _ _ _ hnst => cases hS; exact absurd hg (hnst _ _ _ _)
  | instr_stsh hgi hguard haddr hval =>
    cases hS; rw [hg] at hgi; cases hgi; exact ⟨haddr, hval⟩
  | instr_stshw hgi hguard haddr hval =>
    cases hS; rw [hg] at hgi; cases hgi; exact ⟨haddr, hval⟩
  | weaken hbase hpost _ ih => exact ih hS
  | instr_shfl hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_bar hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldvsh hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ldm hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_mma hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_cpa hgi => cases hS; rw [hg] at hgi; cases hgi
  | instr_ret hret => cases hS; rw [hg] at hret; cases hret
  | instr_st hgi hsp => cases hS; rw [hg] at hgi; cases hgi; rcases hsp with h | h <;> cases h
  | instr_st8 hgi hsp => cases hS; rw [hg] at hgi; cases hgi; rcases hsp with h | h <;> cases h
  | instr_stv hgi => cases hS; rw [hg] at hgi; cases hgi
  | skip => cases hS
  | seq => cases hS
  | ite_true => cases hS
  | ite_false => cases hS
  | ite_merge => cases hS
  | doWhile_base => cases hS
  | doWhile_step => cases hS

theorem exec_stshw_store {L : Launch 𝕜} {tid : Nat} {t : ITy} {w : Width} {a : Address Space.shared.addrTy}
    {v : Operand (.bits w)} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.st .shared t w a v) th sh = .next th' sh') :
    ∃ p q x, th.addrIn? .shared a = some p ∧ L.placeOf tid .shared p t.width.bytes = some q ∧
      Val.chop w t.width (th.eval v) = some x ∧ sh'.shared = sh.shared.store q t.width x := by
  cases hp : th.addrIn? .shared a with
  | none => simp [exec, hp] at h
  | some p =>
    cases hq : L.placeOf tid .shared p t.width.bytes with
    | none => simp [exec, hp, hq, withSome] at h
    | some q =>
      cases hx : Val.chop w t.width (th.eval v) with
      | none =>
        simp [exec, hp, hq, hx, withSome, Launch.spaceAt] at h
        split_ifs at h
      | some x =>
        cases hw : sh.write .shared q t.width x with
        | none =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
        | some sh2 =>
          simp [exec, hp, hq, hx, hw, withSome, Launch.spaceAt] at h
          split_ifs at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [CTAShared.write, CTAShared.store, Option.some.injEq] at hw
          subst hw
          exact ⟨p, q, x, rfl, hq, rfl, rfl⟩

theorem chop64 (v : Val 𝕜) : Val.chop .w64 .w64 v = some v := by
  simp [Val.chop, Width.halves, Width.bits]

/-- Every `st.shared` of the body is a 64-bit store. -/
def stOK : Bool := (flat body).all fun g => match g.instr with
  | .st .shared t w _ _ => decide (t.width = .w64) && decide (w = .w64)
  | _ => true

theorem stOK_ok : stOK = true := by decide +kernel

theorem st_w64 {g : GInstr} (hm : g ∈ flat body) {t : ITy} {w : Width} {a : Address Space.shared.addrTy}
    {v : Operand (.bits w)} (hg : g.instr = .st .shared t w a v) : t.width = .w64 ∧ w = .w64 := by
  have := List.all_eq_true.mp stOK_ok g hm
  rw [hg] at this
  simpa using this

/-- The zeroing stores of shared memory all come before place 3013. -/
def stvOK : Bool := (List.range 5588).all fun k => kdAt k != .stvsh || decide (k < 5325)

set_option maxRecDepth 100000 in
theorem stvOK_c0 : (List.range' 0 1000).all (fun k =>
kdAt k != .stvsh || decide (k < 5325)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c1 : (List.range' 1000 1000).all (fun k =>
kdAt k != .stvsh || decide (k < 5325)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c2 : (List.range' 2000 1000).all (fun k =>
kdAt k != .stvsh || decide (k < 5325)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c3 : (List.range' 3000 1000).all (fun k =>
kdAt k != .stvsh || decide (k < 5325)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c4 : (List.range' 4000 1000).all (fun k =>
kdAt k != .stvsh || decide (k < 5325)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c5 : (List.range' 5000 588).all (fun k =>
kdAt k != .stvsh || decide (k < 5325)) = true := by decide +kernel

theorem stvOK_ok : stvOK = true := by
  unfold stvOK
  refine List.all_eq_true.mpr fun k hk => ?_
  have hk' := List.mem_range.mp hk
  by_cases h0 : k < 1000
  · exact List.all_eq_true.mp stvOK_c0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 2000
  · exact List.all_eq_true.mp stvOK_c1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 3000
  · exact List.all_eq_true.mp stvOK_c2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 4000
  · exact List.all_eq_true.mp stvOK_c3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 5000
  · exact List.all_eq_true.mp stvOK_c4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp stvOK_c5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem stv_early {k : Nat} (hk : k < 5588) (h : kdAt k = .stvsh) : k < 5325 := by
  have := List.all_eq_true.mp stvOK_ok k (List.mem_range.mpr hk)
  simpa [h] using this

theorem kd_stsh {i : Instr} (h : kdOf i = .stsh) :
    ∃ t w a v, i = .st .shared t w a v := by
  unfold kdOf at h
  split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h

theorem iex_some' {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hS : gemmS k = some s)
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

section Step
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat}

/-- A thread step keeps the epilogue's stored cells, and a store adds its own. -/
theorem epi_thread (hcl : L.clustered = false)
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmS k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (hstA : ∀ (o : Fin 128) (q a : Nat), q < 5588 → kdAt q = .stsh →
      envV o (.warpValue (stSite q) 3 1) = some (.int a) → a % 8 = 0)
    (hstD : ∀ (o o' : Fin 128) (q q' a a' : Nat), q < 5588 → q' < 5588 → kdAt q = .stsh → kdAt q' = .stsh →
      (o = o' → q ≠ q') →
      envV o (.warpValue (stSite q) 3 1) = some (.int a) → envV o' (.warpValue (stSite q') 3 1) = some (.int a') →
      a + 8 ≤ a' ∨ a' + 8 ≤ a)
    {ths : Fin 128 → SThread 𝕜} {ks δ : Fin 128 → Nat} {p : Nat} {i : Fin 128} {t' : SThread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hG : GInv L envV M₀ W_all src dst ths sh.toCTALocal ks δ p)
    (hσ : ∃ k ex, TInv L i.val (envV i) M₀ iex decAllG gemmS (W_all i) k ex (ths i))
    (hstep : sexec L i.val (ths i) sh = some (.next t' sh')) :
    EpiOK envV sh'.shared (upd ks i (ks i + 1)) := by
  have hT : TInv L i.val (envV i) M₀ iex decAllG gemmS (W_all i) (ks i) (fun _ => True) (ths i) := by
    rcases hG.pos i with ⟨hk0, hc⟩ | hT
    · obtain ⟨k', ex, hT'⟩ := hσ
      obtain ⟨s, hs, hcs, -⟩ := id hT'
      have : k' = 0 := gemmS_body hs (by rw [← hcs, hc])
      subst this
      rw [hk0]
      exact tinv_mono hT' (fun _ _ => trivial)
    · exact hT
  obtain ⟨s, hs, hcs, hdesc, hbase, -⟩ := hT
  obtain ⟨hk, hkind⟩ := step_kinds hs hcs hstep
  have hepi : EpiOK envV sh.shared ks := hG.epi
  have hupd : ∀ o q, q < upd ks i (ks i + 1) o → ¬ (o = i ∧ q = ks i) → q < ks o := by
    intro o q hqk hn
    by_cases ho : o = i
    · subst ho; simp only [upd, if_true] at hqk
      have : q ≠ ks o := fun h => hn ⟨rfl, h⟩
      omega
    · simpa [upd, ho] using hqk
  have frame : sh'.shared = sh.shared → kdAt (ks i) ≠ .stsh → EpiOK envV sh'.shared (upd ks i (ks i + 1)) := by
    intro hsh hne o q hq hqk
    rw [hsh]
    exact hepi o q hq (hupd o q hqk (fun ⟨h1, h2⟩ => hne (h2 ▸ hq)))
  rcases hkind with ⟨hkd, -, rfl, -⟩ | ⟨gi, rest, th₁, hc, -, hkd, hok, hex, -, -⟩
  · exact frame rfl (by rw [hkd]; decide)
  by_cases hS : kdOf gi.instr = .stsh
  swap
  · by_cases hV : kdOf gi.instr = .stvsh
    · intro o q hq hqk
      exfalso
      have hk3 := stv_early hk (hkd ▸ hV)
      have hle := hG.le o
      simp only [endPos] at hle
      by_cases ho : o = i
      · subst ho
        simp only [upd, if_true] at hqk
        have := stsh_ge (q := q) (by omega) hq
        simp only [epiStart] at this
        omega
      · have hqk' : q < ks o := by simpa [upd, ho] using hqk
        have := epi_late hG hq hqk' i
        omega
    · exact frame (exec_shared hok hV hS hex) (by rw [hkd]; exact hS)
  -- the store
  obtain ⟨t, w, a, v, hgi⟩ := kd_stsh hS
  have hsc : s.cont = .instr gi :: rest := by rw [← hcs, hc]
  obtain ⟨-, htab, hmem, -⟩ := head_info hs hsc
  have hsite : stSite (ks i) = gi.site := by simp [stSite, htab]
  obtain ⟨htw, hw⟩ := st_w64 hmem hgi
  subst hw
  rw [hgi] at hex
  obtain ⟨pa, qa, x, hpa, hqa, hx, hsh'⟩ := exec_stshw_store hex
  rw [htw, chop64, Option.some.injEq] at hx
  subst hx
  have hq' : qa = pa := by
    simp only [Launch.placeOf, Launch.sharedCell, hcl, Bool.not_false, if_true, Bool.false_eq_true,
      false_and, if_false, Option.some.injEq] at hqa
    exact hqa.symm
  subst hq'
  rw [htw] at hsh'
  obtain ⟨r, hie⟩ := iex_some' hs hsc (by intro tgt h; rw [hgi] at h; cases h)
  obtain ⟨haddr, hval⟩ := symStmtT_stshw_inv (hinstr i _ s gi rest r hs hsc hie) hgi
  have hA : envV i (.warpValue gi.site 3 1) = some (.int qa) := haddr _ qa hdesc hbase hpa
  have hVal : ∀ u, envV i (.warpValue gi.site 3 0) = some u →
      Val.Agree .w64 u ((ths i).th.eval v) ∧ u.IntFits .w64 :=
    fun u hu => (hdesc.opnd hbase v).direct u (hval.trans hu)
  have hkS : kdAt (ks i) = .stsh := hkd ▸ hS
  have hal : qa % 8 = 0 := hstA i (ks i) qa hk hkS (hsite ▸ hA)
  intro o q hq hqk
  rw [hsh']
  by_cases hnew : o = i ∧ q = ks i
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [hsite]
    refine ⟨qa, _, hA, store_self _ _ _, fun k h0 h8 => store_near _ _ _ h0 h8,
      fun h16 lo hi => store_below _ _ h16 lo hi, hVal⟩
  · have hqk0 := hupd o q hqk hnew
    have hq3 : q < 5588 := by have := hG.le o; simp only [endPos] at this; omega
    obtain ⟨a₀, v₀, hA₀, hrd, hnear, hbelow, hval₀⟩ := hepi o q hq hqk0
    have hal₀ := hstA o q a₀ hq3 hq hA₀
    have hd := hstD o i q (ks i) a₀ qa hq3 hk hq hkS (fun ho he => hnew ⟨ho, he⟩) hA₀ (hsite ▸ hA)
    have hsp : (∀ lo hi, sh.shared.rd (qa - qa % 16) ≠ some ⟨.w128, .pair lo hi⟩) ∨
        (a₀ ≠ qa - qa % 16 ∧ a₀ ≠ qa - qa % 16 + 8) := by
      by_cases h1 : a₀ = qa - qa % 16
      · left; intro lo hi he; rw [← h1, hrd] at he; cases he
      by_cases h2 : a₀ = qa - qa % 16 + 8
      · left; intro lo hi he
        have h16 : a₀ % 16 = 8 := by omega
        apply hbelow h16 lo hi
        rw [show a₀ - 8 = qa - qa % 16 by omega]; exact he
      · exact .inr ⟨h1, h2⟩
    refine ⟨a₀, v₀, hA₀, ?_, fun k h0 h8 => ?_, fun h16 lo hi he => ?_, hval₀⟩
    · rw [store_other _ _ hal hal₀ hd hsp]; exact hrd
    · have hz : (a₀ + k) % 8 ≠ 0 := by omega
      exact store_none (z := a₀ + k) _ _ hal hz (hnear k h0 h8)
    · exact hbelow h16 lo hi (store_no128 _ _ he)

end Step

end Sol.TcK512.GemmEpiG
