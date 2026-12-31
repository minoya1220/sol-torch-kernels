import Sol.TcK512.GemmWarpE
import Sol.TcK512.GemmEpiG

/-! # The epilogue's stores keep their cells

A thread step keeps `EpiOK`: an epilogue store (`st.shared.b64`) leaves its 64-bit cell at the
address and with the value the valuation gives it, and moves no other store's cell, given that the
valuation's store addresses are 8-aligned and 8 bytes apart (`epi_thread`). -/

namespace Sol.TcK512.GemmEpiE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcK512.GemmRunE Sol.TcK512.GemmPosE Sol.TcK512.GemmInvE Sol.TcK512.GemmThreadE Sol.Tc.MemWin
open Sol.TcK512.GemmPosG (Kd kdOf)
open Sol.TcK512.GemmInvG (barsL cmsL waitsL cpaPos epiStart ph cm lw keyOf Latest bid0)
open Sol.TcK512.GemmEpiG (symStmtT_stshw_inv exec_stshw_store chop64 stOK stOK_ok st_w64 kd_stsh)
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The zeroing stores of shared memory all come before place 3013. -/
def stvOK : Bool := allPlaces fun m k => kdAt m k != .stvsh || decide (k < 5325)

set_option maxRecDepth 100000 in
theorem stvOK_c0 : (List.range' 0 1000).all ((fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c1 : (List.range' 1000 1000).all ((fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c2 : (List.range' 2000 1000).all ((fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c3 : (List.range' 3000 1000).all ((fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c4 : (List.range' 4000 1000).all ((fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_c5 : (List.range' 5000 511).all ((fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stvOK_t : ((List.range 16).all fun m => (List.range (lenV m)).all fun j => (fun m k =>  kdAt m k != .stvsh || decide (k < 5325)) m (kE + j)) = true := by decide +kernel

theorem stvOK_ok : stvOK = true := by
  unfold stvOK allPlaces
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun k hk => ?_, stvOK_t⟩
  have hk' := List.mem_range.mp hk
  have hN : kE = 5511 := rfl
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

theorem stv_early {m : Nat} (hm : m < 16) {k : Nat} (hk : k < endV m) (h : kdAt m k = .stvsh) : k < 5325 := by
  have := allPlaces_at stvOK_ok (fun m k hk => by simp only [kdAt_pre' m hk]) hm hk
  simpa [h] using this

/-- A shared store is before the tail, and the shared table has it. -/
theorem stsh_pre {m : Nat} (hm : m < 16) {k : Nat} (hk : k < endV m) (h : kdAt m k = .stsh) :
    k < kE ∧ kdAt 0 k = .stsh := by
  have hp := (places_at hm hk).2.2.2.2.1
  rw [h] at hp
  simp only [decide_true, beq_iff_eq] at hp
  have hlt : k < kE := by have := (of_decide_eq_true hp.symm).2.1; simp only [kE]; omega
  exact ⟨hlt, by rw [← kdAt_pre' m hlt]; exact h⟩

theorem iex_some' {m : Nat} (hm : m < 16) {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hS : gemmSV m k = some s)
    (hc : s.cont = .instr gi :: rest) (hnb : ∀ tgt, gi.instr ≠ .bra tgt) : ∃ r, iex s.regs gi = some r := by
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmSV_exc hm k s hS hx; rw [hc] at this; cases this
  cases hie : iex s.regs gi with
  | some r => exact ⟨r, rfl⟩
  | none =>
    have ht : tstep iex (decV m) s = none := by rw [tstep_instr hnex hc hnb]; simp [tinstr, hie]
    rcases gemmSV_end hm k s hS ht with h | h
    · rw [hc] at h; cases h
    · rw [hnex] at h; cases h

section Step
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst szs : Fin 128 → Nat → Nat} {mv : Fin 128 → Nat}

/-- A thread step keeps the epilogue's stored cells, and a store adds its own. -/
theorem epi_thread (hcl : L.clustered = false)
    (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmSV (mv i) k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
      SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
    (hstA : ∀ (o : Fin 128) (q a : Nat), q < kE → kdAt 0 q = .stsh →
      envV o (.warpValue (stSite q) 3 1) = some (.int a) → a % 8 = 0)
    (hstD : ∀ (o o' : Fin 128) (q q' a a' : Nat), q < kE → q' < kE → kdAt 0 q = .stsh → kdAt 0 q' = .stsh →
      (o = o' → q ≠ q') →
      envV o (.warpValue (stSite q) 3 1) = some (.int a) → envV o' (.warpValue (stSite q') 3 1) = some (.int a') →
      a + 8 ≤ a' ∨ a' + 8 ≤ a)
    {ths : Fin 128 → SThread 𝕜} {ks δ : Fin 128 → Nat} {p : Nat} {i : Fin 128} {t' : SThread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hG : GInv L envV M₀ W_all src dst szs mv ths sh.toCTALocal ks δ p)
    (hσ : ∃ k ex, TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) k ex (ths i))
    (hstep : sexec L i.val (ths i) sh = some (.next t' sh')) :
    EpiOK envV sh'.shared (upd ks i (ks i + 1)) := by
  have hm := hG.var i
  have hT : TInv L i.val (envV i) M₀ iex (decV (mv i)) (gemmSV (mv i)) (W_all i) (ks i) (fun _ => True) (ths i) := by
    rcases hG.pos i with ⟨hk0, hc⟩ | hT
    · obtain ⟨k', ex, hT'⟩ := hσ
      obtain ⟨s, hs, hcs, -⟩ := id hT'
      have : k' = 0 := gemmS_body hm hs (by rw [← hcs, hc])
      subst this
      rw [hk0]
      exact tinv_mono hT' (fun _ _ => trivial)
    · exact hT
  obtain ⟨s, hs, hcs, hdesc, hbase, -⟩ := hT
  obtain ⟨hk, hkind⟩ := step_kinds hm hs hcs hstep
  have hepi : EpiOK envV sh.shared ks := hG.epi
  have hupd : ∀ o q, q < upd ks i (ks i + 1) o → ¬ (o = i ∧ q = ks i) → q < ks o := by
    intro o q hqk hn
    by_cases ho : o = i
    · subst ho; simp only [upd, if_true] at hqk
      have : q ≠ ks o := fun h => hn ⟨rfl, h⟩
      omega
    · simpa [upd, ho] using hqk
  have frame : sh'.shared = sh.shared → kdAt (mv i) (ks i) ≠ .stsh → EpiOK envV sh'.shared (upd ks i (ks i + 1)) := by
    intro hsh hne o q hq hqk
    rw [hsh]
    refine hepi o q hq (hupd o q hqk (fun ⟨h1, h2⟩ => hne ?_))
    subst h2
    rw [kdAt_pre' _ (kdAt0_stsh_lt hq)]; exact hq
  rcases hkind with ⟨hkd, -, rfl, -⟩ | ⟨gi, rest, th₁, hc, -, hkd, hok, hex, -, -⟩
  · exact frame rfl (by rw [hkd]; decide)
  by_cases hS : kdOf gi.instr = .stsh
  swap
  · by_cases hV : kdOf gi.instr = .stvsh
    · intro o q hq hqk
      exfalso
      have hk3 := stv_early hm hk (hkd ▸ hV)
      by_cases ho : o = i
      · subst ho
        simp only [upd, if_true] at hqk
        have := stsh_ge (q := q) (by simp only [kE]; omega) hq
        simp only [epiStart] at this
        omega
      · have hqk' : q < ks o := by simpa [upd, ho] using hqk
        have := epi_late hG hq hqk' i
        omega
    · exact frame (exec_shared hok hV hS hex) (by rw [hkd]; exact hS)
  -- the store
  obtain ⟨t, w, a, v, hgi⟩ := kd_stsh hS
  have hsc : s.cont = .instr gi :: rest := by rw [← hcs, hc]
  obtain ⟨-, htab, hmem, -⟩ := head_info hm hs hsc
  have hkS' : kdAt (mv i) (ks i) = .stsh := hkd ▸ hS
  obtain ⟨hkE, hkS⟩ := stsh_pre hm hk hkS'
  have hsite : stSite (ks i) = gi.site := by simp [stSite, ← tabAt_pre' (mv i) hkE, htab]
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
  obtain ⟨r, hie⟩ := iex_some' hm hs hsc (by intro tgt h; rw [hgi] at h; cases h)
  obtain ⟨haddr, hval⟩ := symStmtT_stshw_inv (hinstr i _ s gi rest r hs hsc hie) hgi
  have hA : envV i (.warpValue gi.site 3 1) = some (.int qa) := haddr _ qa hdesc hbase hpa
  have hVal : ∀ u, envV i (.warpValue gi.site 3 0) = some u →
      Val.Agree .w64 u ((ths i).th.eval v) ∧ u.IntFits .w64 :=
    fun u hu => (hdesc.opnd hbase v).direct u (hval.trans hu)
  have hal : qa % 8 = 0 := hstA i (ks i) qa hkE hkS (hsite ▸ hA)
  intro o q hq hqk
  rw [hsh']
  by_cases hnew : o = i ∧ q = ks i
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [hsite]
    refine ⟨qa, _, hA, store_self _ _ _, fun k h0 h8 => store_near _ _ _ h0 h8,
      fun h16 lo hi => store_below _ _ h16 lo hi, hVal⟩
  · have hqk0 := hupd o q hqk hnew
    have hq3 : q < kE := kdAt0_stsh_lt hq
    obtain ⟨a₀, v₀, hA₀, hrd, hnear, hbelow, hval₀⟩ := hepi o q hq hqk0
    have hal₀ := hstA o q a₀ hq3 hq hA₀
    have hd := hstD o i q (ks i) a₀ qa hq3 hkE hq hkS (fun ho he => hnew ⟨ho, he⟩) hA₀ (hsite ▸ hA)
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

end Sol.TcK512.GemmEpiE
