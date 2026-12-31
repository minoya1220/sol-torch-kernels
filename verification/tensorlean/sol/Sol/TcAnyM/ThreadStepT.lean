import Sol.TcAnyM.StepFactsT

/-! # The thread step of the CTA invariant, for T tiles

The K = 512 `thread_step` over the T-tile trace: a thread step keeps `GInvT`, the thread moving one
place on. Its three obligations stay hypotheses, as at K = 512. -/

set_option linter.unusedSectionVars false

namespace Sol.TcAnyM.ThreadM
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.Tc.SymTc Sol.TcAnyM Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K Sol.TcKS.GemmRunG
open Sol.Tc.Gemm (body flat)

theorem step_atT {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) :
    cmT T (k + 1) = cmT T k + (if kdT T k = .commit then 1 else 0) ∧
    phT T (k + 1) = phT T k + (if kdT T k = .bar then 1 else 0) ∧
    lwT T (k + 1) = (match kdT T k with | .wait n => cmT T k - n | _ => lwT T k) ∧
    lwT T k ≤ cmT T k ∧ (kdT T k = .stvsh → k < 312) :=
  ⟨cm_succT T k, ph_succT T k, lw_succ h9 hk, lw_le_cm h9, stv_pre h9⟩

theorem places_atT {T k : Nat} (h9 : 9 ≤ T) (hk : k < endT T) :
    (kdT T k = .bar ↔ ∃ p, p < n_bar T ∧ pos_bar T p = k) ∧ True ∧ (kdT T k = .cpa ↔ IsCp T k) ∧ True ∧
    (kdT T k = .stsh → epiT T ≤ k) :=
  ⟨bar_iffT h9 hk, trivial, cpa_iffT h9 hk, trivial, stsh_geT h9⟩

section Step
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
  (hT : T = T0 + 3 * m) (h4 : T ≤ 1000)
variable {L : Launch 𝕜} {envV : Fin 128 → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin 128 → Nat → Width → Prop} {K : Nat → Option Nat} {W_all : Fin 128 → List SymGlobalWrite}
  {src dst : Fin 128 → Nat → Nat}
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmST M T T0 m k = some s → s.cont = .instr gi :: rest →
    iexT M T0 m s.regs gi = some r →
    SymStmtT L i.val (envV i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decS T g = some b → g.evalVal (envV i) M₀ = some (.int (if b then 1 else 0)))
  (hcpa : ∀ (i : Fin 128) (k : Nat) (st : SThread 𝕜) (sh₁ : CTAShared 𝕜) (th₁ : Thread 𝕜) (sh₂ : CTAShared 𝕜)
    (gi : GInstr) (rest : List Stmt),
    TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k (fun _ => True) st →
    st.cont = .instr gi :: rest →
    kdOf gi.instr = .cpa → exec L i.val gi.instr st.th sh₁ = .next th₁ sh₂ →
    sh₂.inflight = sh₁.inflight ++ [.asyncCopy (src i k) (dst i k) 16 16 i.val none])

include hM hT0 hm hT h4 hinstr hdec hcpa in
/-- A thread step keeps the GEMM's CTA invariant: the thread moves one place on. -/
theorem thread_step {ths : Fin 128 → SThread 𝕜} {ks δ : Fin 128 → Nat} {p : Nat}
    {i : Fin 128} {t' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (hG : GInvT L envV M₀ W_all src dst M T T0 m ths sh.toCTALocal ks δ p)
    (hrun : (ths i).th.status = .running)
    (hσ : ∃ k ex, TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) k ex (ths i))
    (hshl : ∀ gi rest, (ths i).cont = .instr gi :: rest → ShLoadAt L i.val (envV i) gi (ths i).th sh)
    (hstep : sexec L i.val (ths i) sh = some (.next t' sh'))
    (hepi : EpiOKT envV M T T0 m sh'.shared (upd ks i (ks i + 1))) :
    GInvT L envV M₀ W_all src dst M T T0 m (upd ths i t') sh'.toCTALocal (upd ks i (ks i + 1)) δ p := by
  have h9 : 9 ≤ T := by omega
  have hTv : TInv L i.val (envV i) M₀ (iexT M T0 m) (decS T) (gemmST M T T0 m) (W_all i) (ks i) (fun _ => True) (ths i) := by
    rcases hG.pos i with ⟨hk0, hc⟩ | hTv
    · obtain ⟨k', ex, hTv'⟩ := hσ
      obtain ⟨s, hs, hcs, -⟩ := id hTv'
      have : k' = 0 := gemmST_body hs (by rw [← hcs, hc])
      subst this
      rw [hk0]
      exact tinv_mono hTv' (fun _ _ => trivial)
    · exact hTv
  obtain ⟨hk, hTv', hnb, hgrp, hst, hbars, hshd, hinf0, hinfC, hinfM, hwait⟩ :=
    step_effects_T hM hT0 hm hT h4 hinstr hdec hcpa hTv hrun hshl hstep
  obtain ⟨hcm, hph, hlw, hlwc, hstv⟩ := step_atT h9 hk
  obtain ⟨hpb, hpc, hpa, hpw, hps⟩ := places_atT h9 hk
  set k := ks i with hkdef
  have hupd_i : ∀ {β : Type} (f : Fin 128 → β) (b : β), upd f i b i = b := fun f b => by simp [upd]
  have hupd_j : ∀ {β : Type} (f : Fin 128 → β) (b : β) (j : Fin 128), j ≠ i → upd f i b j = f j :=
    fun f b j hj => by simp [upd, hj]
  -- the status before and after
  have hnbar : t'.th.status ≠ .atBar bid0 := by rcases hst with h | ⟨-, h⟩ <;> rw [h] <;> simp
  -- the commits before the place, when it is not a commit
  have hcm_nc : kdT T k ≠ .commit → cmT T (k + 1) = cmT T k := fun h => by simp [hcm, h]
  have hnc_cpa : kdT T k = .cpa → kdT T k ≠ .commit := fun h h' => by rw [h] at h'; cases h'
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, hG.ple, fun j => ?_, ⟨?_, fun w => ?_⟩, fun key hkey => ?_,
    fun op hop => ?_, fun hpre o q hq hqk hlat hnot => ?_, hepi⟩
  -- pos
  · by_cases hj : j = i
    · rw [hj, hupd_i, hupd_i]; exact .inr hTv'
    · rw [hupd_j _ _ _ hj, hupd_j _ _ _ hj]; exact hG.pos j
  -- le
  · by_cases hj : j = i
    · rw [hj, hupd_i]; omega
    · rw [hupd_j _ _ _ hj]; exact hG.le j
  -- grp
  · by_cases hj : j = i
    · rw [hj, hupd_i, hupd_i, hgrp, hG.grp, hcm, ← hkdef]
      split <;> omega
    · rw [hupd_j _ _ _ hj, hupd_j _ _ _ hj]; exact hG.grp j
  -- stand
  · by_cases hj : j = i
    · rw [hj, hupd_i, hupd_i]
      rcases hG.stand i with ⟨hp, hle, -⟩ | ⟨-, -, h⟩
      · left
        refine ⟨by rw [hph, if_neg hnb]; simpa using hp, fun h8 => ?_, hst⟩
        have hle' := hle h8
        have hne : k ≠ pos_bar T p := fun he => hnb (hpb.mpr ⟨p, h8, he.symm⟩)
        rw [← hkdef] at hle'
        omega
      · rw [hrun] at h; cases h
    · rw [hupd_j _ _ _ hj, hupd_j _ _ _ hj]; exact hG.stand j
  -- bars0: the count
  · show (sh'.bars (0, bid0)).count = none
    rw [hbars]; exact hG.bars0.1
  -- bars0: the warps
  · show w ∈ (sh'.bars (0, bid0)).warps ↔ _
    rw [hbars, hG.bars0.2 w]
    by_cases hw : i.val / 32 = w
    · constructor
      · rintro ⟨-, h⟩; exact absurd (h i hw) (by rw [hrun]; simp)
      · rintro ⟨-, h⟩; exact absurd (by have := h i hw; rwa [hupd_i] at this) hnbar
    · constructor
      · rintro ⟨hw4, h⟩
        refine ⟨hw4, fun j hj => ?_⟩
        rw [hupd_j _ _ _ (fun he => hw (he ▸ hj))]; exact h j hj
      · rintro ⟨hw4, h⟩
        refine ⟨hw4, fun j hj => ?_⟩
        have := h j hj
        rwa [hupd_j _ _ _ (fun he => hw (he ▸ hj))] at this
  -- barsO
  · show sh'.bars key = {}
    rw [hbars]; exact hG.barsO key hkey
  -- infl
  · -- an old copy of thread `i`, one place on, at a place that is not a commit
    have hpres : kdT T k ≠ .commit → ∀ q, IsCp T q → q < k → LatestT T q k → (cmT T q < cmT T k → lwT T k ≤ cmT T q) →
        opOfT src dst T δ i q k ∈ sh.inflight →
        q < k + 1 ∧ opOfT src dst T δ i q (k + 1) = opOfT src dst T δ i q k ∧ LatestT T q (k + 1) ∧
          (cmT T q < cmT T (k + 1) → lwT T (k + 1) ≤ cmT T q) := by
      intro hC q hq hqk hlat hlwq hin
      have hcmk := hcm_nc hC
      refine ⟨by omega, by simp only [opOfT, hcmk], latest_succT.mpr ⟨hlat, fun hkc hlt he => ?_⟩, ?_⟩
      · have := keys_atT h9 hkc hq hlt he.symm
        have := hlwq this.1
        omega
      · rw [hcmk]
        intro hlt
        rcases hkw : kdT T k with _ | _ | _ | m | _ | _ | _ | _ | _ | _ | _ <;> rw [hkw] at hlw <;>
          simp only at hlw <;> rw [hlw] <;> try exact hlwq hlt
        have hw := hwait m hkw _ hin (src i q) (dst i q) 16 16 (cmT T q + δ i) (by simp [opOfT, hlt])
        rw [hG.grp i, ← hkdef] at hw
        omega
    by_cases hA : kdT T k = .cpa
    · rw [hinfC hA] at hop
      rcases List.mem_append.mp hop with hop | hop
      · obtain ⟨o, q, hq, hqk, rfl, hlat, hlwq⟩ := hG.infl op hop
        by_cases ho : o = i
        · rw [ho] at hop hqk hlat hlwq ⊢
          obtain ⟨h1, h2, h3, h4⟩ := hpres (hnc_cpa hA) q hq hqk hlat hlwq hop
          exact ⟨i, q, hq, by rw [hupd_i]; exact h1, by rw [hupd_i, h2], by rw [hupd_i]; exact h3,
            by rw [hupd_i]; exact h4⟩
        · exact ⟨o, q, hq, by rw [hupd_j _ _ _ ho]; exact hqk, by rw [hupd_j _ _ _ ho],
            by rw [hupd_j _ _ _ ho]; exact hlat, by rw [hupd_j _ _ _ ho]; exact hlwq⟩
      · simp only [List.mem_singleton] at hop
        subst hop
        refine ⟨i, k, hpa.mp hA, by rw [hupd_i]; omega, ?_, ?_, ?_⟩
        · rw [hupd_i]; simp [opOfT, hcm_nc (hnc_cpa hA)]
        · rw [hupd_i]; intro q' _ h1 h2; omega
        · rw [hupd_i, hcm_nc (hnc_cpa hA)]; intro h; omega
    by_cases hC : kdT T k = .commit
    · rw [hinfM hC] at hop
      obtain ⟨op0, hop0, rfl⟩ := List.mem_map.mp hop
      obtain ⟨o, q, hq, hqk, rfl, hlat, hlwq⟩ := hG.infl op0 hop0
      have hcm1 : cmT T (k + 1) = cmT T k + 1 := by simp [hcm, hC]
      have hlw1 : lwT T (k + 1) = lwT T k := by rw [hlw, hC]
      by_cases ho : o = i
      · rw [ho] at hqk hlat hlwq ⊢
        have hle : cmT T q ≤ cmT T k := cm_monoT (by omega)
        refine ⟨i, q, hq, by rw [hupd_i]; omega, ?_, ?_, ?_⟩
        · rw [hupd_i, hG.grp i, commitF_selfT hcm1 hle]
        · rw [hupd_i]
          exact latest_succT.mpr ⟨hlat, fun hkc => absurd (hpa.mpr hkc) (by rw [hC]; decide)⟩
        · rw [hupd_i, hlw1, hcm1]
          intro hlt
          by_cases h : cmT T q < cmT T k
          · exact hlwq h
          · omega
      · refine ⟨o, q, hq, by rw [hupd_j _ _ _ ho]; exact hqk, ?_, by rw [hupd_j _ _ _ ho]; exact hlat,
          by rw [hupd_j _ _ _ ho]; exact hlwq⟩
        rw [hupd_j _ _ _ ho, commitF_otherT ho]
    · rw [hinf0 hA hC] at hop
      obtain ⟨o, q, hq, hqk, rfl, hlat, hlwq⟩ := hG.infl op hop
      by_cases ho : o = i
      · rw [ho] at hop hqk hlat hlwq ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hpres hC q hq hqk hlat hlwq hop
        exact ⟨i, q, hq, by rw [hupd_i]; exact h1, by rw [hupd_i, h2], by rw [hupd_i]; exact h3,
          by rw [hupd_i]; exact h4⟩
      · exact ⟨o, q, hq, by rw [hupd_j _ _ _ ho]; exact hqk, by rw [hupd_j _ _ _ ho],
          by rw [hupd_j _ _ _ ho]; exact hlat, by rw [hupd_j _ _ _ ho]; exact hlwq⟩
  -- cells
  · have hpre' : ∀ j, ks j < epiT T := fun j => by
      have := hpre j
      by_cases hj : j = i
      · rw [hj, hupd_i] at this; rw [hj]; omega
      · rwa [hupd_j _ _ _ hj] at this
    have hki := hpre i
    rw [hupd_i] at hki
    have hS : kdT T k ≠ .stsh := fun h => by have := hps h; omega
    have hV : kdT T k ≠ .stvsh := by
      intro h
      have h312 := hstv h
      have hp0 : p = 0 := by
        rcases hG.stand i with ⟨hp, -, -⟩ | ⟨-, -, h'⟩
        · rw [← hp]; exact ph_smallT h9 (by omega)
        · rw [hrun] at h'; cases h'
      have hq351 := (cpa_ltT h9 hq).1
      by_cases ho : o = i
      · rw [ho, hupd_i] at hqk; omega
      · rw [hupd_j _ _ _ ho] at hqk
        rcases hG.stand o with ⟨-, hle, -⟩ | ⟨-, he, -⟩
        · have := hle (by rw [hp0]; unfold n_bar; omega); rw [hp0] at this; simp [pos_bar, pre_bar] at this; omega
        · rw [hp0] at he; simp [pos_bar, pre_bar] at he; omega
    show ChunkHoldsT M₀ sh'.shared _ _
    rw [hshd hV hS]
    by_cases ho : o = i
    · rw [ho, hupd_i] at hqk hlat hnot
      rw [ho]
      by_cases hqe : q = k
      · exfalso
        rw [hqe] at hq hnot
        have hA := hpa.mpr hq
        apply hnot
        show _ ∈ sh'.inflight
        rw [hinfC hA]
        simp [opOfT, hcm_nc (hnc_cpa hA)]
      · have hqk' : q < k := by omega
        have hlat0 : LatestT T q k := (latest_succT.mp hlat).1
        have hnot0 : opOfT src dst T δ i q k ∉ sh.inflight := by
          intro hin
          apply hnot
          show _ ∈ sh'.inflight
          by_cases hA : kdT T k = .cpa
          · rw [hinfC hA]
            have : opOfT src dst T δ i q (k + 1) = opOfT src dst T δ i q k := by
              simp only [opOfT, hcm_nc (hnc_cpa hA)]
            rw [this]; exact List.mem_append_left _ hin
          by_cases hC : kdT T k = .commit
          · rw [hinfM hC, hG.grp i]
            have hcm1 : cmT T (k + 1) = cmT T k + 1 := by simp [hcm, hC]
            rw [← commitF_selfT hcm1 (cm_monoT (by omega))]
            exact List.mem_map_of_mem hin
          · rw [hinf0 hA hC]
            have : opOfT src dst T δ i q (k + 1) = opOfT src dst T δ i q k := by
              simp only [opOfT, hcm_nc hC]
            rw [this]; exact hin
        exact hG.cells hpre' i q hq hqk' hlat0 hnot0
    · rw [hupd_j _ _ _ ho] at hqk hlat hnot
      have hnot0 : opOfT src dst T δ o q (ks o) ∉ sh.inflight := by
        intro hin
        apply hnot
        show _ ∈ sh'.inflight
        by_cases hA : kdT T k = .cpa
        · rw [hinfC hA]; exact List.mem_append_left _ hin
        by_cases hC : kdT T k = .commit
        · rw [hinfM hC, ← commitF_otherT (i := i) (g := (ths i).th.cpGroups) ho]
          exact List.mem_map_of_mem hin
        · rw [hinf0 hA hC]; exact hin
      exact hG.cells hpre' o q hq hqk hlat hnot0

end Step

end Sol.TcAnyM.ThreadM
