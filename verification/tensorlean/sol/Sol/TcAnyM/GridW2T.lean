import Sol.TcAnyM.CtaFullT
import Sol.TcAnyM.GridWT
import Sol.TcAnyM.WW.WW9_0
import Sol.TcAnyM.WW.WW9_1
import Sol.TcAnyM.WW.WW9_2
import Sol.TcAnyM.WW.WW9_3
import Sol.TcAnyM.WW.WW10_0
import Sol.TcAnyM.WW.WW10_1
import Sol.TcAnyM.WW.WW10_2
import Sol.TcAnyM.WW.WW10_3
import Sol.TcAnyM.WW.WW11_0
import Sol.TcAnyM.WW.WW11_1
import Sol.TcAnyM.WW.WW11_2
import Sol.TcAnyM.WW.WW11_3

/-! # The output writes of the `T`-tile run: from the drains' checked writes -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal

set_option maxRecDepth 4000 in
/-- A global store of the `T`-tile run stands for the `T0` drain's step `j`, in its last checked stretch. -/
theorem stvg_drainT {M T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} {gi : GInstr} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = .instr gi :: rest)
    {t : ITy} {w : Width} {x : Address (.bits .w64)} {vs : List (Operand (.bits w))}
    (hi : gi.instr = .stv .global t w x vs) :
    ∃ j c c', j < nOf T0 ∧ ((T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j)) ∧
      recD T0 j = some c ∧ CRel (TripRel m) c c' ∧ s.regs = c'.regs ∧
      (∃ f kk, c.fr = f :: kk ∧ f.dec Sol.Tc.Gemm.body = some (.instr gi)) ∧ stepDM (stwOf T0) T0 c = true := by
  obtain ⟨hk, -, hkdF⟩ := Sol.TcAnyM.ThreadM.head_info_T hM hT0 hm hT h4 hs hc
  have hkd : kdF T k = some .stvg := (hkdF .stvg).mpr ⟨by rw [hi]; rfl, by rw [hi]; rfl⟩
  obtain ⟨hlt, hd⟩ := stvg_place hkd
  have hbar : barLast T = barLast T0 + 1734 * m := by
    show 1221 + 578 * (T - 3) = 1221 + 578 * (T0 - 3) + 1734 * m
    rcases hT0 with rfl | rfl | rfl <;> omega
  have hb0 : 4134 ≤ barLast T0 := by rcases hT0 with rfl | rfl | rfl <;> simp [barLast]
  have hj : k = 4134 + 1734 * m + (barLast T0 + (k - barLast T) - 4134) := by omega
  set j := barLast T0 + (k - barLast T) - 4134 with hjdef
  have hjv : j = barLast T0 + (k - barLast T) - 4134 := hjdef
  have hjn : j < nOf T0 := by
    rcases hT0 with rfl | rfl | rfl <;> simp only [nOf] <;>
      (rcases hd with h | h | h | h <;> rw [h] at hjv <;> simp only [barLast] at hjv <;> omega)
  have hj0 : (T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
      (rcases hd with h | h | h | h <;> rw [h] at hjv <;> simp only [barLast] at hjv <;> omega)
  obtain ⟨c, c', hc1, hc2, hrel⟩ := place_drain hM hT0 hm hT h4 hjn.le
  have hs' := hs
  rw [gemmST_eq, hj, hc2, Option.bind_some] at hs'
  obtain ⟨f, kk, hfr, hfd, hreg⟩ := cdecode_head hs' hc
  have hfr' : c.fr = f :: kk := hrel.1.trans hfr
  obtain ⟨c0, h01, h02⟩ := walkDM_at (M := M) (drainW_of hT0) j hjn.le
  have hc0 : c0 = c := by unfold recD at hc1; rw [h01] at hc1; injection hc1
  subst hc0
  have hstep := (walkDM_sound (M := M) (drainW_of hT0)).2 j hjn c0 h02
  exact ⟨j, c0, c', hjn, hj0, hc1, hrel, hreg, ⟨f, kk, hfr', hfd⟩, hstep⟩

/-- The drain's step at `j` runs its head instruction. -/
theorem recD_step {T0 j : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hj : j < nOf T0) {c : CSt}
    (hc : recD T0 j = some c) {f : Frame} {kk : List Frame} {gi : GInstr} (hfr : c.fr = f :: kk)
    (hfd : f.dec Sol.Tc.Gemm.body = some (.instr gi)) : ∃ r, iexL (stwOf T0) c.regs gi = some r := by
  obtain ⟨c2, h21, -⟩ := walkDM_at (M := 0) (drainW_of hT0) (j + 1) hj
  unfold recD at hc
  rw [cstepN_add, hc, Option.bind_some] at h21
  simp only [cstepN] at h21
  rcases hst : ctstep Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) c with _ | ⟨c3, r⟩ <;> rw [hst] at h21
  · cases h21
  rcases Sol.TcAnyM.ctstep_res hst with ⟨-, hno⟩ | ⟨f', k', gi', hf', hd', hr⟩
  · exact absurd hfd (hno f kk gi hfr)
  · rw [hfr] at hf'
    injection hf' with e1 e2
    subst e1
    rw [hfd] at hd'
    injection hd' with e3
    injection e3 with e4
    subst e4
    exact ⟨r, hr⟩

theorem ww_of {T0 q : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hq : q < 4) {j : Nat} (hj : j < nOf T0)
    (hj0 : (T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j)) {c : CSt}
    (hc : recD T0 j = some c) : stvWOK (stwOf T0) q c = true := by
  rcases hT0 with rfl | rfl | rfl
  · have := hj0.1 rfl
    unfold recD at hc
    rw [show j = 1900 + (j - 1900) by omega, cstepN_add] at hc
    have hk := ck9_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 1900 < 132 := by simp [nOf] at hj; omega
    interval_cases q
    · exact walkW_sound ww9_0 _ hj' c hc
    · exact walkW_sound ww9_1 _ hj' c hc
    · exact walkW_sound ww9_2 _ hj' c hc
    · exact walkW_sound ww9_3 _ hj' c hc
  · have := hj0.2.1 rfl
    unfold recD at hc
    rw [show j = 2500 + (j - 2500) by omega, cstepN_add] at hc
    have hk := ck10_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 2500 < 110 := by simp [nOf] at hj; omega
    interval_cases q
    · exact walkW_sound ww10_0 _ hj' c hc
    · exact walkW_sound ww10_1 _ hj' c hc
    · exact walkW_sound ww10_2 _ hj' c hc
    · exact walkW_sound ww10_3 _ hj' c hc
  · have := hj0.2.2 rfl
    unfold recD at hc
    rw [show j = 3100 + (j - 3100) by omega, cstepN_add] at hc
    have hk := ck11_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 3100 < 88 := by simp [nOf] at hj; omega
    interval_cases q
    · exact walkW_sound ww11_0 _ hj' c hc
    · exact walkW_sound ww11_1 _ hj' c hc
    · exact walkW_sound ww11_2 _ hj' c hc
    · exact walkW_sound ww11_3 _ hj' c hc

end Sol.TcAnyM

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal
open Sol.Tc.Gemm (body flat)

/-- A step's writes come from a place with an instruction at its head. -/
theorem writes_memT {M T T0 m k : Nat} {sw : SymGlobalWrite}
    (h : sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k) :
    ∃ s gi rest r, gemmST M T T0 m k = some s ∧ s.cont = .instr gi :: rest ∧ iexT M T0 m s.regs gi = some r ∧
      sw ∈ r.writes := by
  unfold writesAt at h
  rcases hs : gemmST M T T0 m k with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  rcases ht : tstep (iexT M T0 m) (decS T) s with _ | ⟨s', r⟩
  · rw [ht] at h; cases h
  rw [ht] at h
  simp only at h
  unfold tstep at ht
  split_ifs at ht
  split at ht
  case h_6 gi rest hc =>
    split at ht
    · cases ht
    unfold tinstr at ht
    rcases hie : iexT M T0 m s.regs gi with _ | r'
    · rw [hie] at ht; cases ht
    rw [hie] at ht
    simp only at ht
    split_ifs at ht <;>
      (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht
       exact ⟨s, gi, rest, r', rfl, hc, hie, h⟩)
  all_goals (repeat' split at ht)
  all_goals first
    | (cases ht; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨-, rfl⟩ := ht; simp [Sol.Tc.SymTc.nilRes] at h)

set_option maxRecDepth 100000 in
/-- Global writes only at a global vector store. -/
theorem iex_wT {M T0 m : Nat} {pr : PureRegs} {gi : GInstr} {r : PureExecResult} (hie : iexT M T0 m pr gi = some r)
    (hm : gi ∈ flat body) : r.writes = [] ∨ ∃ t w a vs, gi.instr = .stv .global t w a vs := by
  have hng := List.all_eq_true.mp Sol.TcAnyM.GnoGStOK_ok gi hm
  unfold iexT iexC at hie
  simp only [pathExecT] at hie
  split_ifs at hie with h1 h2 h3
  · cases hie; exact .inl rfl
  · exact .inl (Sol.TcAnyM.GshvCase_w hie)
  · exact .inl (Sol.TcAnyM.GtcCase_w hie)
  · obtain ⟨r0, h0, hr⟩ := Option.map_eq_some_iff.mp hie
    have := Sol.TcAnyM.Gpure_w h0 (fun t w a v he => by rw [he] at hng; simp at hng)
    subst hr
    exact this

/-- Every write of the `T`-tile run: 32-bit, unguarded, each address a polynomial in C. -/
theorem out_factsT {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {k : Nat} {sw : SymGlobalWrite}
    (h : sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k) :
    sw.width = .w32 ∧ sw.guard = .const 1 ∧ ∀ t < 128, ∃ p, pev (CT t) sw.addr = some p ∧ inCT p = true := by
  obtain ⟨s, gi, rest, r, hs, hc, hie, hsw⟩ := writes_memT h
  obtain ⟨-, hmem, -⟩ := head_info_T hM hT0 hm hT h4 hs hc
  rcases iex_wT hie hmem with hw | ⟨t, w, x, vs, hi⟩
  · rw [hw] at hsw; cases hsw
  obtain ⟨j, c, c', hjn, hj0, hc1, hrel, hreg, ⟨f, kk, hfr, hfd⟩, hstep⟩ := stvg_drainT hM hT0 hm hT h4 hs hc hi
  obtain ⟨r0, hr0⟩ := recD_step hT0 hjn hc1 hfr hfd
  have hW' : instrDM (stwOf T0) c.regs gi = true := by
    simp only [stepDM, Bool.and_eq_true, hfr] at hstep
    simpa [hfd] using hstep.2
  have hok := instrDM_gst hW' (by simp [notGSt, hi])
  have hie' : iexC (TLy M (stwExt m (stwOf T0))) c'.regs gi = some r := by rw [← hreg]; exact hie
  have hweq := stv_writes hok hrel.2.2 (iexL_le M _ hr0) hie'
  rw [← hweq] at hsw
  have hq : ∀ q < 4, wrCheckT q r0.writes = true := by
    intro q hq
    have := ww_of hT0 hq hjn hj0 hc1
    simp only [stvWOK, hfr, hfd, hi, hr0] at this
    exact this
  have h0 := hq 0 (by omega)
  simp only [wrCheckT, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨hw32, hg⟩, -⟩ := h0 sw hsw
  refine ⟨hw32, ?_, fun t' ht' => ?_⟩
  · split at hg
    · assumption
    · cases hg
  · have hk := hq (t' / 32) (by omega)
    simp only [wrCheckT, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    have := (hk sw hsw).2 t' (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this

end Sol.TcAnyM.ThreadM
