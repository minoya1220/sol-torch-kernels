import Sol.TcAnyM.WLall9
import Sol.TcAnyM.WLall10
import Sol.TcAnyM.WLall11

/-! # Every output write of the `T`-tile run passes `outOK` in every lane -/

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcAnyM
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG
open Sol.Tc.Poly (pev ival eval InB allDvd sub add scale mul atom const)
open PtxSem.Symbolic.GridSoundVal
open Sol.Tc.Gemm (body flat)

theorem wv_of {T0 a : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (ha : a < 8) {j : Nat} (hj : j < nOf T0)
    (hj0 : (T0 = 9 → 1900 ≤ j) ∧ (T0 = 10 → 2500 ≤ j) ∧ (T0 = 11 → 3100 ≤ j)) {c : CSt}
    (hc : recD T0 j = some c) : stvVOK T0 a c = true := by
  rcases hT0 with rfl | rfl | rfl
  · have := hj0.1 rfl
    unfold recD at hc
    rw [show j = 1900 + (j - 1900) by omega, cstepN_add] at hc
    have hk := ck9_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 1900 < 132 := by simp [nOf] at hj; omega
    exact stvV_of_L fun q hq => walkL_sound (wl9 a q ha hq) _ hj' c hc
  · have := hj0.2.1 rfl
    unfold recD at hc
    rw [show j = 2500 + (j - 2500) by omega, cstepN_add] at hc
    have hk := ck10_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 2500 < 110 := by simp [nOf] at hj; omega
    exact stvV_of_L fun q hq => walkL_sound (wl10 a q ha hq) _ hj' c hc
  · have := hj0.2.2 rfl
    unfold recD at hc
    rw [show j = 3100 + (j - 3100) by omega, cstepN_add] at hc
    have hk := ck11_at
    unfold recD at hk; rw [hk, Option.bind_some] at hc
    have hj' : j - 3100 < 88 := by simp [nOf] at hj; omega
    exact stvV_of_L fun q hq => walkL_sound (wl11 a q ha hq) _ hj' c hc

theorem out_okT {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {k : Nat} {sw : SymGlobalWrite}
    (h : sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k) : ∀ t < 128, outOK T0 t sw = true := by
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
  intro t' ht'
  have hq := wv_of hT0 (a := t' / 16) (by omega) hjn hj0 hc1
  simp only [stvVOK, hfr, hfd, hi, hr0, List.all_eq_true] at hq
  exact hq sw hsw t' (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end Sol.TcAnyM.ThreadM
