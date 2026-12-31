import Sol.TcAnyM.HinstrT

/-! # The GEMM's CTA obligation for `T` tiles, the launch facts discharged

For CTA `c` of a launch with `T` k-tiles (`LaunchT`) inside a copy-cell box (`cpaCellOK Z B9`, at most
`Z` batches, `T - 3 ≤ B9`): the start state, every instruction, every branch decision and the write list
are discharged. What is left: global memory's 16-bit loads fit 16 bits, and the copies' sources hold
finite bf16 values. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.GridBridge

namespace Sol.TcAnyM.ThreadM
open Sol.TcAny Sol.TcAnyS Sol.TcKS.GemmRunG Sol.Tc.SymTc
open Sol.Tc.Gemm (body flat)

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem cta_clusterT {L : Launch 𝕜} (n : Nat) : (L.cta n).cluster = L.cluster := by
  unfold Launch.cta; split <;> rfl

theorem gemmST_zero (M T T0 m : Nat) :
    gemmST M T T0 m 0 = some ⟨[body], initPureRegs0, false⟩ := by
  rw [gemmST_eq]; rfl

/-- All the run's global writes. -/
def W_allT (M T T0 m : Nat) (_ : Fin 128) : List SymGlobalWrite :=
  (List.range (endT T + 1)).flatMap (writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m))

section
variable {M T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)
include hM hT0 hm hT h4

theorem gemmST_none {k : Nat} (hk : endT T < k) : gemmST M T T0 m k = none := by
  obtain ⟨e, he, hex⟩ := runT_end (M := M) hM hT0 hm hT h4
  rw [gemmST_eq]
  unfold runT at he ⊢
  rw [show k = endT T + ((k - endT T - 1) + 1) by omega, cstepN_add, he]
  simp [cstepN_exited hex]

theorem hW_okT (i : Fin 128) (k : Nat) (sw : SymGlobalWrite)
    (h : sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k) : sw ∈ W_allT M T T0 m i := by
  by_cases hk : k < endT T + 1
  · exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, h⟩
  · simp [writesAt, gemmST_none hM hT0 hm hT h4 (by omega : endT T < k)] at h

end

theorem hWc_okT (M T T0 m : Nat) (i : Fin 128) :
    ∀ sw ∈ W_allT M T T0 m i, ∃ k, sw ∈ writesAt (iexT M T0 m) (decS T) (gemmST M T T0 m) k := by
  intro sw h
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
  exact ⟨k, hk⟩

section Full
variable {Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size} {T pA pB pC Z B9 : Nat}
  (hF : LaunchT Lg T pA pB pC) (hz : Lg.nctaid.z ≤ Z) (h9 : T - 3 ≤ B9) (hok : cpaCellOK Z B9 = true)
  {M T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m) (hT : T = T0 + 3 * m)
  (h4 : T ≤ 1000)

include hF in
theorem hinit_okT (M T0 m : Nat) (i : Fin 128) (rf : RegFile 𝕜) :
    (gemmST M T T0 m 0).isSome ∧ (∀ s, gemmST M T T0 m 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envT Lg M₀ c M T T0 m i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envT Lg M₀ c M T T0 m i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := (Lg.cta c.val).sharedBase i.val }) := by
  refine ⟨by rw [gemmST_zero]; rfl, fun s hs => ?_⟩
  rw [gemmST_zero] at hs
  cases hs
  refine ⟨rfl, rfl, ?_⟩
  show initPureRegs0.toSymRegs.DescribesVal _ _ _ ∧ initPureRegs0.toSymRegs.BaseReadsVal _ _ _
  rw [PureRegs.toSymRegs_init]
  exact PtxSem.Symbolic.Reconstruct.StepVal.initSymRegs0_init_val
    (fun c' k => by rw [envT_nonwarp Lg M₀ c M T T0 m i _ (by intros; simp)]; rfl)
    (by rw [cta_clusterT]; exact hF.cluster) rf

include hF in
theorem hcl_okT : (Lg.cta c.val).clustered = false := by
  simp [Launch.clustered, cta_clusterT, hF.cluster, Dim3.size]

include hF hz h9 hok hM hT0 hm hT h4 in
/-- The GEMM's CTA obligation for `T` tiles, for CTA `c` of a launch: nothing left but that global
memory's 16-bit loads fit 16 bits and the copies' sources hold finite bf16 values. -/
def gemmCtaFullT (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ (o : Fin 128) cp cc, cp < n_cp T → cc < 8 →
      ∃ r : 𝕜, M₀.load (srcV Lg M₀ c M T o cp + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜))) :=
  gemmCtaVT (L := Lg.cta c.val) (R_env := R_envT Lg M₀ c M T) (W_all := W_allT M T T0 m) hM hT0 hm hT h4
    (hinit_okT hF M T0 m) (hinstr_okT hF hz h9 hok hM hT0 hm hT h4 hM16)
    (fun i => hdec_okT hF M₀ c M T0 m i) (hW_okT hM hT0 hm hT h4) (hWc_okT M T T0 m)
    (hcl_okT hF) hM16 hMb (fun o q hq => hsal_okT hF hz h9 hok hM hT0 hm hT h4 o q hq)
    (fun _ q cc hq hc => ⟨rfl, q, hq, cc, hc, rfl⟩)

end Full

end Sol.TcAnyM.ThreadM
