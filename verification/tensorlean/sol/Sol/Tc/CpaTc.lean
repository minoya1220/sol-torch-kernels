import Sol.Tc.CtaTc
import Sol.Tc.CpAsync

/-! # `cp.async` completions in the CTA obligation

`hasync_of_copies` reduces `CTAAuxSound.ofTc`'s async obligation, for a kernel whose only copies in
flight are `cp.async` ones, to what the completed copy does to the shared invariant `Q`: a copy
writes no register and no global memory, so every thread keeps its invariant. The one fact a
kernel needs is that the copied global cells still hold the launch's data, which the patched
`async_sound` supplies through the threads' read footprints (`tensorlean-async-reads.patch`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem setRegs_nil {n : Nat} (s : SCTAConfig 𝕜 n) : s.setRegs [] = s.threads := by
  funext i; rfl

variable {n : Nat} {L : Launch 𝕜} {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
  {R_env : Fin n → Nat → Width → Prop} {W_all : Fin n → List SymGlobalWrite} {body : Stmt}
  {K : Nat → Option Nat} {r_init r_final : Fin n → SymRegs} {e : Fin n → Bool}

/-- The async obligation of `CTAAuxSound.ofTc` for a kernel whose copies in flight are all
`cp.async` copies (`hall`, a consequence of `Q`): it suffices that a completed copy keeps `Q`. -/
theorem hasync_of_copies
    (hinit : ∀ (i : Fin n) (rf : RegFile 𝕜),
      (r_init i).DescribesVal (envV i) M₀ rf ∧
      (r_init i).BaseReadsVal (envV i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase i.val })
    (hbody : ∀ i : Fin n, SymStmtT L i.val (envV i) M₀ (R_env i) K (r_init i) body (r_final i) (W_all i) (e i))
    (Q : CTALocal 𝕜 → Prop)
    (hall : ∀ (sh : CTAShared 𝕜), Q sh.toCTALocal → ∀ op ∈ sh.inflight,
      ∃ src dst size m t g, op = .asyncCopy src dst size m t g)
    (hcopy : ∀ (s : SCTAConfig 𝕜 n) (j src dst size m t : Nat) (g : Option Nat),
      Q s.sh.toCTALocal →
      (∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r) →
      s.sh.inflight[j]? = some (.asyncCopy src dst size m t g) →
      Q ({ s.sh with inflight := s.sh.inflight.eraseIdx j, shared := (s.sh.shared.copy dst s.sh.global src m).zero (dst + m) (size - m) } : CTAShared 𝕜).toCTALocal) :
    ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State)
      (j : Nat) (op : AsyncOp) (rs : List (Nat × RegFile 𝕜)) (sh' : CTAShared 𝕜),
      Q s.sh.toCTALocal →
      (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ i) (s.threads i)) →
      (∀ i a_r w_r, R_env i a_r w_r → s.sh.global.load a_r w_r = M₀.load a_r w_r) →
      s.sh.inflight[j]? = some op →
      op.ready s.sh.inflight →
      performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok (rs, sh') →
      sh'.global = s.sh.global ∧ Q sh'.toCTALocal ∧
        ∃ σ' : ∀ i : Fin n, ((hbody i).toThreadSim (hinit i)).State,
          (∀ i, ((hbody i).toThreadSim (hinit i)).inv (σ' i) (s.setRegs rs i)) ∧
          (∀ i sw, ((hbody i).toThreadSim (hinit i)).execd (σ' i) sw ↔
            ((hbody i).toThreadSim (hinit i)).execd (σ i) sw) := by
  intro s σ j op rs sh' hQ hinv hreads hin _ hperf
  obtain ⟨src, dst, size, m, t, g, rfl⟩ := hall s.sh hQ op (List.mem_of_getElem? hin)
  rw [performAsync_asyncCopy] at hperf
  simp only [Except.ok.injEq, Prod.mk.injEq] at hperf
  obtain ⟨rfl, rfl⟩ := hperf
  refine ⟨rfl, hcopy s j src dst size m t g hQ hreads hin, σ, fun i => ?_, fun _ _ => Iff.rfl⟩
  rw [setRegs_nil]; exact hinv i

end Sol.Tc.SymTc
