import Sol.TcK512.GemmMmaDataG
import Sol.TcK512.GemmShflDataG
import Sol.TcK512.GemmEpiDataG

/-! # The GEMM's CTA obligation with its valuation

`gemmCta` for the valuation `envV`, with every data fact discharged: the `ldmatrix`, `mma.sync` and
shuffle values, the epilogue's shared loads, the copies' issue, alignment and disjointness, and the
epilogue stores' addresses. What it still takes: the launch is not clustered, global memory's
16-bit loads fit 16 bits and the copies' sources hold finite bf16 values, and the trace
simulation's own facts (`hinit`, `hinstr`, `hdec`, `hW`, `hWc`) and the read footprint (`hR`). -/

namespace Sol.TcK512.GemmEnvG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.TcK512.GemmRunG Sol.TcK512.GemmPosG
  Sol.TcK512.GemmInvG Sol.TcK512.GemmAddrG Sol.TcK512.GemmSoundG
open Sol.Tc.Gemm (body flat)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

variable {L Lg : Launch 𝕜} {M₀ : Mem 𝕜} {c : Fin Lg.nctaid.size}
  {R_env : Fin 128 → Nat → Width → Prop}
  {W_all : Fin 128 → List SymGlobalWrite}
  (hinit : ∀ (i : Fin 128) (rf : RegFile 𝕜),
    (gemmS 0).isSome ∧ (∀ s, gemmS 0 = some s → s.cont = [body] ∧ s.exited = false ∧
      s.regs.toSymRegs.DescribesVal (envV Lg M₀ c i) M₀ rf ∧
      s.regs.toSymRegs.BaseReadsVal (envV Lg M₀ c i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val }))
  (hinstr : ∀ (i : Fin 128) k s gi rest r, gemmS k = some s → s.cont = .instr gi :: rest → iex s.regs gi = some r →
    SymStmtT L i.val (envV Lg M₀ c i) M₀ (R_env i) K s.regs.toSymRegs (.instr gi) r.regs.toSymRegs r.writes r.mayExit)
  (hdec : ∀ (i : Fin 128) g b, decAllG g = some b → g.evalVal (envV Lg M₀ c i) M₀ = some (.int (if b then 1 else 0)))
  (hW : ∀ (i : Fin 128) k sw, sw ∈ writesAt iex decAllG gemmS k → sw ∈ W_all i)
  (hWc : ∀ (i : Fin 128), ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iex decAllG gemmS k)

include hinit hinstr hdec hW hWc in
/-- The GEMM's CTA obligation for its valuation. -/
def gemmCtaV (ha : Sol.Tc.Poly.InB Bd (aOf Lg c))
    (hce : ∀ i : Fin 128, Sol.ConcSound (ceG i.val (aOf Lg c)) (envV Lg M₀ c i) M₀) (hcl : L.clustered = false)
    (hM16 : ∀ x v, M₀.load x .w16 = some v → v.IntFits .w16)
    (hMb : ∀ o q cc, o < 128 → q ∈ cpaPos → cc < 8 → ∃ r : 𝕜, M₀.load (srcN (aOf Lg c) o q + 2 * cc) .w16 = some (.num .bf16 (r : ExtReal 𝕜)))
    (hR : ∀ (o : Fin 128) q cc, q ∈ cpaPos → cc < 8 → R_env o (srcN (aOf Lg c) o.val q + 2 * cc) .w16) :
    CTAAuxSound L (envV Lg M₀ c) M₀ R_env W_all body
      (fun i => trSim hinit gemmS_next gemmS_end gemmS_after gemmS_exc hinstr hdec hW hWc i) :=
  gemmCta (src := fun o q => srcN (aOf Lg c) o.val q) (dst := fun o q => dstN o.val q) hinit hinstr hdec hW hWc hcl
    (fun s σ t₀ ws ht0 g0 k0 ds a hinv hP hgrp hc0 hg q p V hq hp hv =>
      ldm_data hcl hM16 hinstr s σ t₀ ws ht0 g0 k0 ds a hinv hP hgrp hc0 hg q p V hq hp hv)
    (fun s σ t₀ ws ht0 g0 k0 d a b cr hinv hP hgrp hc0 hg =>
      mma_data hMb hinstr s σ t₀ ws ht0 g0 k0 d a b cr hinv hP hgrp hc0 hg)
    (fun s σ t₀ ws ht0 g0 k0 d a z _ hP hgrp hc0 hg => shfl_data hinstr s t₀ ws ht0 g0 k0 d a z hP hgrp hc0 hg)
    (fun s i hP hrun gi k hc => shl_data hcl s i hP hrun gi k hc)
    (cpa_issue ha hce hcl (envV_tid Lg M₀ c) (fun i key Dt St z h => envV_cpaT Lg M₀ c ha i (hce i) key Dt St z h) hinstr)
    (fun o q hq => dst_al o.isLt hq)
    (fun o q o' q' hq hq' hne => dst_disj o.isLt o'.isLt hq hq' (fun ⟨h1, h2⟩ => hne ⟨Fin.ext h1, h2⟩))
    (fun o q hq => src_al ha o.isLt hq)
    hR (hstA_ok Lg M₀ c) (hstD_ok Lg M₀ c)

end Sol.TcK512.GemmEnvG
