import Sol.Tc.GemmMmaDataE
import Sol.Tc.GemmShflDataE
import Sol.Tc.GemmEpiDataE

/-! # The GEMM's CTA obligation with its valuation (edge launch)

`gemmCtaV` for the valuation `envV`, on each thread's own trace `gemmSV (mv i)` (`mv i < 16`), with every data fact
discharged: the `ldmatrix`, `mma.sync` and shuffle values, the epilogue's shared loads, and the copies' issue,
alignment and disjointness. -/

namespace Sol.Tc.GemmEnvE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunE Sol.Tc.GemmPosE
  Sol.Tc.GemmInvE Sol.Tc.GemmAddrE Sol.Tc.GemmSoundE
open Sol.Tc.GemmInvG (cpaPos)
open Sol.Tc.Gemm (body flat)
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {R_env : Fin 128 → Nat → Width → Prop}
  {W_all : Fin 128 → List SymGlobalWrite} {mv : Fin 128 → Nat}
  (hmv : ∀ i : Fin 128, mv i < 16)
  (hinit : ∀ (i : Fin 128) (rf : RegFile 𝕜),
    (gemmSV (mv i) 0).isSome ∧ (∀ s, gemmSV (mv i) 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV Lg M₀ c i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmSV (mv i) k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
    SymStmtT L i.val (envV Lg M₀ c i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decV (mv i) g = some b → g.evalVal (envV Lg M₀ c i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin 128) k sw, sw ∈ writesAt iex (decV (mv i)) (gemmSV (mv i)) k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin 128), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iex (decV (mv i)) (gemmSV (mv i)) k)

include hmv hinit hinstr hdec hW hWc in
/-- The GEMM's CTA obligation for its valuation. -/
def gemmCtaV (ha : Sol.Tc.Poly.InB Bd (aOf Lg c))
    (hce : ∀ i : Fin 128, Sol.ConcSound (ceG i.val (aOf Lg c)) (envV Lg M₀ c i) M₀) (hcl : L.clustered = false)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → szN (aOf Lg c) o q = 16 → cc < 8 → ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hR : ∀ (o : Fin 128) q cc, q ∈ cpaPos → szN (aOf Lg c) o.val q = 16 → cc < 8 →
      R_env o (srcN (aOf Lg c) o.val q + 2 * cc) .w16) :
    CTAAuxSound L (envV Lg M₀ c) M₀ R_env W_all body
      (fun i => trSimI (S := fun i => gemmSV (mv i)) (dec := fun i => decV (mv i)) hinit (fun i => gemmSV_next (mv i))
        (fun i => gemmSV_end (hmv i)) (fun i => gemmSV_after (hmv i)) (fun i => gemmSV_exc (hmv i)) hinstr hdec hW hWc i) :=
  gemmCta (src := fun o q => srcN (aOf Lg c) o.val q) (dst := fun o q => dstN o.val q)
    (szs := fun o q => szN (aOf Lg c) o.val q) hmv hinit hinstr hdec hW hWc hcl
    (fun s σ t₀ ws ht0 g0 k0 ds a hinv hP hgrp hc0 hg q p V hq hp hv =>
      ldm_data hcl hM16 hinstr s σ t₀ ws ht0 g0 k0 ds a hinv hP hgrp hc0 hg q p V hq hp hv)
    (fun s σ t₀ ws ht0 g0 k0 d a b cr hinv hP hgrp hc0 hg =>
      mma_data hMb hinstr s σ t₀ ws ht0 g0 k0 d a b cr hinv hP hgrp hc0 hg)
    (fun s σ t₀ ws ht0 g0 k0 d a z _ hP hgrp hc0 hg => shfl_data hinstr s t₀ ws ht0 g0 k0 d a z hP hgrp hc0 hg)
    (fun s i hP hrun gi k hc => shl_data hcl s i hP hrun gi k hc)
    (fun i k st sh₁ th₁ sh₂ gi rest hT hc hkd he =>
      cpa_issue ha hce hcl (envV_tid Lg M₀ c)
        (fun i key Dt St Pt h => (envV_cpaST Lg M₀ c ha i (hce i) key Dt St Pt h).imp_right fun h => ⟨h.1, h.2.1⟩)
        hinstr i (hmv i) k st sh₁ th₁ sh₂ gi rest hT hc hkd he)
    (fun o q hq => dst_al o.isLt hq)
    (fun o q o' q' hq hq' hne => dst_disj o.isLt o'.isLt hq hq' (fun ⟨h1, h2⟩ => hne ⟨Fin.ext h1, h2⟩))
    (fun o q hq => src_al ha o.isLt hq)
    (fun o q _ => szN_cases _ _ _)
    hR (hstA_ok Lg M₀ c) (hstD_ok Lg M₀ c)

end Sol.Tc.GemmEnvE
