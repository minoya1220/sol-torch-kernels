import Sol.TcAnyM.WarpT
import Sol.Tc.StCell

/-! # The epilogue's stores keep their cells, for T tiles

The K = 512 `GemmEpiG` over the T-tile trace: a thread step keeps `EpiOKT`; an epilogue store leaves
its 64-bit cell, given that the valuation's store addresses are 8-aligned and 8 bytes apart. -/

set_option linter.unusedSectionVars false
namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG Sol.Tc.MemWin
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)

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

theorem stv_earlyT {T k : Nat} (h9 : 9 ≤ T) (h : kdT T k = .stvsh) : k < lateT T := by
  have := stv_pre h9 h; unfold lateT barLast; omega

theorem kd_stsh {i : Instr} (h : kdOf i = .stsh) :
    ∃ t w a v, i = .st .shared t w a v := by
  unfold kdOf at h
  split at h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases h

include hM hT0 hm hT h4 in
theorem iex_some' {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hS : gemmST M T T0 m k = some s)
    (hc : s.cont = .instr gi :: rest) (hnb : ∀ tgt, gi.instr ≠ .bra tgt) : ∃ r, iexT M T0 m s.regs gi = some r := by
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmST_exc hM hT0 hm hT h4 k s hS hx; rw [hc] at this; cases this
  cases hie : iexT M T0 m s.regs gi with
  | some r => exact ⟨r, rfl⟩
  | none =>
    have ht : tstep (iexT M T0 m) (decS T) s = none := by rw [tstep_instr hnex hc hnb]; simp [tinstr, hie]
    rcases gemmST_end hM hT0 hm hT h4 k s hS ht with h | h
    · rw [hc] at h; cases h
    · rw [hnex] at h; cases h

section Step
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat}

include hM hT0 hm hT h4 in
/-- A thread step keeps the epilogue's stored cells, and a store adds its own. -/
theorem epi_thread (hcl : L.clustered = false)
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest → iexT M T0 m s.regs gi = some r →
      SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (hstA : ∀ (o : Fin 128) (q a : Nat), q < endT T → kdT T q = .stsh →
      envV o (.warpValue (stSiteT M T T0 m q) 3 1) = some (.int a) → a % 8 = 0)
    (hstD : ∀ (o o' : Fin 128) (q q' a a' : Nat), q < endT T → q' < endT T → kdT T q = .stsh → kdT T q' = .stsh →
      (o = o' → q ≠ q') →
      envV o (.warpValue (stSiteT M T T0 m q) 3 1) = some (.int a) → envV o' (.warpValue (stSiteT M T T0 m q') 3 1) = some (.int a') →
      a + 8 ≤ a' ∨ a' + 8 ≤ a)
    {ths : Fin 128 → SThread 𝕜} {ks δ : Fin 128 → Nat} {p : Nat} {i : Fin 128} {t' : SThread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths sh.toCTALocal ks δ p)
    (hσ : ∃ k ex, TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k ex (ths i))
    (hstep : sexec L i.val (ths i) sh = some (.next t' sh')) :
    EpiOKT envV M T T0 m sh'.shared (upd ks i (ks i + 1)) := by
  have h9 : 9 ≤ T := by omega
  have hTv : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (ks i) (fun _ => True) (ths i) := by
    rcases hG.pos i with ⟨hk0, hc⟩ | hTv
    · obtain ⟨k', ex, hT'⟩ := hσ
      obtain ⟨s, hs, hcs, -⟩ := id hT'
      have : k' = 0 := gemmST_body hs (by rw [← hcs, hc])
      subst this
      rw [hk0]
      exact tinv_mono hT' (fun _ _ => trivial)
    · exact hTv
  obtain ⟨s, hs, hcs, hdesc, hbase, -⟩ := hTv
  obtain ⟨hk, hkind⟩ := step_kinds_T hM hT0 hm hT h4 hs hcs hstep
  have hepi : EpiOKT envV M T T0 m sh.shared ks := hG.epi
  have hupd : ∀ o q, q < upd ks i (ks i + 1) o → ¬ (o = i ∧ q = ks i) → q < ks o := by
    intro o q hqk hn
    by_cases ho : o = i
    · subst ho; simp only [upd, if_true] at hqk
      have : q ≠ ks o := fun h => hn ⟨rfl, h⟩
      omega
    · simpa [upd, ho] using hqk
  have frame : sh'.shared = sh.shared → kdT T (ks i) ≠ .stsh → EpiOKT envV M T T0 m sh'.shared (upd ks i (ks i + 1)) := by
    intro hsh hne o q hq hqk
    rw [hsh]
    exact hepi o q hq (hupd o q hqk (fun ⟨h1, h2⟩ => hne (h2 ▸ hq)))
  rcases hkind with ⟨hkd, -, rfl, -⟩ | ⟨gi, rest, th₁, hc, -, hkd, hok, hex, -, -⟩
  · exact frame rfl (by unfold kdT; rw [hkd]; decide)
  by_cases hS : kdOf gi.instr = .stsh
  swap
  · by_cases hV : kdOf gi.instr = .stvsh
    · intro o q hq hqk
      exfalso
      have hk3 := stv_earlyT h9 (show kdT T (ks i) = .stvsh by rw [kdT_eq_kdW hkd]; unfold kdW; rw [hV]; rfl)
      have hle := hG.le o
      skip
      by_cases ho : o = i
      · subst ho
        simp only [upd, if_true] at hqk
        have := stsh_geT h9 hq
        unfold epiT lateT at *
        omega
      · have hqk' : q < ks o := by simpa [upd, ho] using hqk
        have := epi_lateT h9 hG hq hqk' i
        omega
    · exact frame (exec_shared hok hV hS hex) (by rw [kdT_eq_kdW hkd]; unfold kdW; split <;> simp_all)
  -- the store
  obtain ⟨t, w, a, v, hgi⟩ := kd_stsh hS
  have hsc : s.cont = .instr gi :: rest := by rw [← hcs, hc]
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hsc
  have hsite : stSiteT M T T0 m (ks i) = gi.site := by unfold stSiteT; rw [hs]; simp only [hsc]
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
  obtain ⟨r, hie⟩ := iex_some' hM hT0 hm hT h4 hs hsc (by intro tgt h; rw [hgi] at h; cases h)
  obtain ⟨haddr, hval⟩ := symStmtT_stshw_inv (hinstr i _ s gi rest r hs hsc hie) hgi
  have hA : envV i (.warpValue gi.site 3 1) = some (.int qa) := haddr _ qa hdesc hbase hpa
  have hVal : ∀ u, envV i (.warpValue gi.site 3 0) = some u →
      Val.Agree .w64 u ((ths i).th.eval v) ∧ u.IntFits .w64 :=
    fun u hu => (hdesc.opnd hbase v).direct u (hval.trans hu)
  have hkS : kdT T (ks i) = .stsh := by rw [kdT_eq_kdW hkd, kdW, hS]; rfl
  have hal : qa % 8 = 0 := hstA i (ks i) qa hk hkS (hsite ▸ hA)
  intro o q hq hqk
  rw [hsh']
  by_cases hnew : o = i ∧ q = ks i
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [hsite]
    refine ⟨qa, _, hA, store_self _ _ _, fun k h0 h8 => store_near _ _ _ h0 h8,
      fun h16 lo hi => store_below _ _ h16 lo hi, hVal⟩
  · have hqk0 := hupd o q hqk hnew
    have hq3 : q < endT T := by have := hG.le o; omega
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

end Sol.TcAnyM.ThreadM
