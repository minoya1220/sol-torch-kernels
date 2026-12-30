import Sol.TcAnyM.OutVal2T
import Sol.TcAnyM.CV9
import Sol.TcAnyM.CV10
import Sol.TcAnyM.CV11

/-! # Every cell of each CTA's C tile is written, for `T` tiles

The drain's four output stores, in the 128 lanes, write 2048 four-byte cells: every even column of
every row of the 64 × 64 tile (`coverOK`, checked by the kernel on the stores' recorded writes).
Each of those writes is one of the run's (`cover_write`), so every cell is written (`coverT`). -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal
open Sol.Tc.Gemm (body flat)

/-! ## Decoded states -/

theorem dec_steps {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool} :
    ∀ (n : Nat) {c c' : CSt} {s : TSt}, cdecode body c = some s → cstepN body iexec dec n c = some c' →
      ∃ s', cdecode body c' = some s'
  | 0, c, c', s, hd, h => by
    simp only [cstepN, Option.some.injEq] at h; subst h; exact ⟨s, hd⟩
  | n + 1, c, c', s, hd, h => by
    simp only [cstepN] at h
    split at h
    · rename_i c2 r hst
      have hs := ctstep_sound (iexec := iexec) (dec := dec) hd
      rw [hst] at hs
      simp only [Option.map_some] at hs
      rcases ht : tstep iexec dec s with _ | ⟨s2, r2⟩
      · rw [ht] at hs; cases hs
      · rw [ht] at hs
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        exact dec_steps n hs.1 h
    · cases h

theorem cs0_dec : ∃ s, cdecode body cs0 = some s := ⟨_, rfl⟩


theorem cdecode_consT {c : CSt} {s : TSt} (hd : cdecode body c = some s) {f : Frame} {kk : List Frame}
    (hfr : c.fr = f :: kk) {st : Stmt} (hf : f.dec body = some st) :
    ∃ rest, s.cont = st :: rest ∧ s.regs = c.regs ∧ s.exited = c.exited := by
  obtain ⟨fr, regs, ex⟩ := c
  unfold cdecode at hd
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  simp only at hfr
  subst hfr
  obtain ⟨st', l', hst, -, rfl⟩ := mapM_cons_some hl
  rw [hf] at hst; cases hst
  exact ⟨l', rfl, rfl, rfl⟩

section Launch
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
include hM hT0 hm hT h4

/-- A step's writes, when its head is an instruction the executor runs. -/
theorem writesAt_eqT {k : Nat} {s : TSt} {gi : GInstr} {rest : List Stmt} (hs : gemmST M T T0 m k = some s)
    (hc : s.cont = .instr gi :: rest) (hnb : ∀ tgt, gi.instr ≠ .bra tgt) {r : PureExecResult}
    (hie : iexT M T0 m s.regs gi = some r) : writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k = r.writes := by
  have hnex : s.exited = false := by
    cases hx : s.exited
    · rfl
    · have := gemmST_exc hM hT0 hm hT h4 k s hs hx; rw [hc] at this; cases this
  have ht := tstep_instr (iexec := iexT M T0 m) (dec := decS T) hnex hc hnb
  unfold writesAt
  rw [hs]
  simp only
  rw [ht]
  unfold tinstr
  rw [hie]
  by_cases hme : r.mayExit = true
  · by_cases hno : (isRetI gi.instr && gi.guard.isNone && rest.isEmpty) = true
    · simp [hme, hno]
    · have ht0 : tstep (iexT M T0 m) (decS T) s = none := by
        rw [ht]; unfold tinstr; rw [hie]; simp [hme, hno]
      rcases gemmST_end hM hT0 hm hT h4 k s hs ht0 with h | h
      · rw [hc] at h; cases h
      · rw [hnex] at h; cases h
  · simp [hme]

omit hm hT h4 in
theorem stvJ_facts {q : Nat} (hq : q < 4) : stvJ T0 q < nOf T0 ∧
    ((T0 = 9 → 1900 ≤ stvJ T0 q) ∧ (T0 = 10 → 2500 ≤ stvJ T0 q) ∧ (T0 = 11 → 3100 ≤ stvJ T0 q)) := by
  rcases hT0 with rfl | rfl | rfl <;> interval_cases q <;> decide

/-- **Store `q`'s writes are the run's**, for every thread. -/
theorem cover_write {q : Nat} (hq : q < 4) {gi : GInstr} {ws : List SymGlobalWrite}
    (hst : stWrites T0 q = some (gi, ws)) {w : SymGlobalWrite} (hw : w ∈ ws) (i : Fin 128) :
    w ∈ W_allT M T T0 m i := by
  unfold stWrites at hst
  split at hst
  · rename_i cst hcs
    split at hst
    · rename_i f kk hfr
      split at hst
      · rename_i gi' hfd
        split at hst
        · rename_i ty wd x vs hi
          rcases hr0e : iexL (stwOf T0) cst.regs gi' with _ | r0
          · rw [hr0e] at hst; cases hst
          rw [hr0e] at hst
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          rw [stState_eq hT0 hq] at hcs
          obtain ⟨hjn, hj0⟩ := stvJ_facts hM hT0 hq
          generalize stvJ T0 q = j at hcs hjn hj0
          obtain ⟨c, c', hc1, hc2, hrel⟩ := place_drain hM hT0 hm hT h4 hjn.le
          rw [hcs] at hc1
          cases hc1
          obtain ⟨s0, hs0⟩ := cs0_dec
          obtain ⟨s, hs⟩ := dec_steps (iexec := iexC (TLy M (stwExt m (stwOf T0)))) (dec := decS T)
            (4134 + 1734 * m + j) hs0 hc2
          have hgs : gemmST M T T0 m (4134 + 1734 * m + j) = some s := by
            rw [gemmST_eq, hc2, Option.bind_some, hs]
          have hfr' : c'.fr = f :: kk := hrel.1.symm.trans hfr
          obtain ⟨rest, hcont, hreg, -⟩ := cdecode_consT hs hfr' hfd
          have hnb : ∀ tgt, gi'.instr ≠ .bra tgt := by intro tgt h; rw [hi] at h; cases h
          obtain ⟨r, hie⟩ := iex_someT hM hT0 hm hT h4 hgs hcont hnb
          obtain ⟨c0, h01, h02⟩ := walkDM_at (M := M) (drainW_of hT0) j hjn.le
          have hc0 : c0 = cst := by unfold recD at hcs; rw [h01] at hcs; injection hcs
          subst hc0
          have hstep := (walkDM_sound (M := M) (drainW_of hT0)).2 j hjn c0 h02
          have hW' : instrDM (stwOf T0) c0.regs gi' = true := by
            simp only [stepDM, Bool.and_eq_true, hfr] at hstep
            simpa [hfd] using hstep.2
          have hok := instrDM_gst hW' (by simp [notGSt, hi])
          have hie' : iexC (TLy M (stwExt m (stwOf T0))) c'.regs gi' = some r := by rw [← hreg]; exact hie
          have hweq := stv_writes hok hrel.2.2 (iexL_le M _ hr0e) hie'
          apply hW_okT hM hT0 hm hT h4 i (4134 + 1734 * m + j) w
          rw [writesAt_eqT hM hT0 hm hT h4 hgs hcont hnb hie, ← hweq]
          exact hw
        all_goals cases hst
      all_goals cases hst
    · cases hst
  · cases hst

end Launch

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem codes_of {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : coverOK (codesOf T0) = true := by
  rcases hT0 with rfl | rfl | rfl
  · rw [codes9_eq]; exact cov9
  · rw [codes10_eq]; exact cov10
  · rw [codes11_eq]; exact cov11

section Cover
variable {L : Launch 𝕜} {T pA pB pC : Nat} (hF : LaunchT L T pA pB pC)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
include hF hM hT0 hm hT h4

/-- **Every 4-byte cell of CTA `c`'s C tile is written by some thread.** -/
theorem coverT (M₀ : Mem 𝕜) (c : Fin L.nctaid.size) (r cc : Nat) (hr : r < 64) (hcc : cc < 64) (he : cc % 2 = 0) :
    ∃ (i : Fin 128) (sw : SymGlobalWrite), sw ∈ W_allT M T T0 m i ∧
      sw.RunsAt (envT L M₀ c M T T0 m i) M₀ (cAddrT L pC c r cc) := by
  have hA := inB_okT hF c
  have hcov := codes_of hT0
  simp only [coverOK, List.all_eq_true, List.mem_range] at hcov
  have hin := hcov r hr (cc / 2) (by omega)
  rw [show 64 * r + 2 * (cc / 2) = 64 * r + cc by omega] at hin
  simp only [List.contains_iff_mem, codesOf, List.mem_flatMap, List.mem_range] at hin
  obtain ⟨q, hq, hq'⟩ := hin
  split at hq'
  · rename_i gi ws hst
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hq'
    obtain ⟨t, ht, w, hw, hcode⟩ := hq'
    have hwW := cover_write hM hT0 hm hT h4 hq hst hw ⟨t, ht⟩
    obtain ⟨k, hk⟩ := hWc_okT M T T0 m ⟨t, ht⟩ w hwW
    obtain ⟨hw32, hg, -⟩ := out_factsT hM hT0 hm hT h4 hk
    have hok := out_okT hM hT0 hm hT h4 hk t ht
    unfold outOK at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok
      obtain ⟨-, hok⟩ := hok
      split at hok
      · rename_i p hpv
        simp only [hpv] at hcode
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨hsub, hr64⟩, -⟩, -⟩, -⟩ := hok
        have hc2 : (decRCT p).2 < 64 := by simp only [decRCT]; omega
        have h1 : (decRCT p).1 = r := by omega
        have h2 : (decRCT p).2 = cc := by omega
        rw [h1, h2] at hsub
        refine ⟨⟨t, ht⟩, w, hwW, ?_, ?_, ?_⟩
        · rw [hg]; rfl
        · rw [evalV_of (conc_okT hF M₀ c M T0 m ⟨t, ht⟩) (Sol.Tc.Poly.pev_sound (good_CT t hA) _ hpv),
            eval_sub_nil hsub, outPT_eval hF c]
        · rw [hw32]
          simp only [Width.bytes, cAddrT, Nat.mul_assoc 64]
          have := hF.pC16
          omega
      · simp at hok
    · cases hok
  · simp at hq'

end Cover

end Sol.TcAnyM.ThreadM
