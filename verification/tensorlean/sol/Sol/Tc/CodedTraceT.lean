import Sol.Tc.CodedTrace

/-! # A coded trace that stops at a branch

`CodedTrace`'s facts for a trace whose last state `cN` (after `N` steps) cannot step, though it has
something left to run: a branch the lanes take different ways (`TraceSimT`'s `kE = N`). -/

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

section FactsT

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec : SymTerm → Option Bool}
  {c0 cN : CSt} {N : Nat}

theorem codedS_atN (hN : cstepN B iexec dec N c0 = some cN) : codedS B iexec dec c0 N = cdecode B cN := by
  unfold codedS; rw [hN]; rfl

variable (hN : cstepN B iexec dec N c0 = some cN) (hnone : ctstep B iexec dec cN = none)
include hN hnone

theorem codedS_stopT {k : Nat} {s : TSt} (hS : codedS B iexec dec c0 k = some s) (ht : tstep iexec dec s = none) :
    k = N := by
  obtain ⟨c, hc, hd⟩ := codedS_some hS
  have hct := (ctstep_none_iff hd).2 ht
  rcases Nat.lt_trichotomy k N with hlt | rfl | hgt
  · obtain ⟨j, rfl⟩ : ∃ j, N = k + (j + 1) := ⟨N - k - 1, by omega⟩
    rw [cstepN_add, hc] at hN
    simp only [Option.bind_some] at hN
    rw [cstepN_none hct] at hN; cases hN
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = N + (j + 1) := ⟨k - N - 1, by omega⟩
    rw [cstepN_add, hN] at hc
    simp only [Option.bind_some] at hc
    rw [cstepN_none hnone] at hc; cases hc

theorem codedS_afterT : ∀ k, N < k → codedS B iexec dec c0 k = none := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = N + (j + 1) := ⟨k - N - 1, by omega⟩
  unfold codedS
  rw [cstepN_add, hN]
  simp [cstepN_none hnone]

end FactsT

end Sol.Tc.SymTc
