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

namespace Sol.Tc.SymTc

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! ## A trace under a decision that decides more

`dec'` takes every decision `dec` takes (and perhaps more): a coded run under `dec` is one under
`dec'`. -/

section Ext

variable {B : Stmt} {iexec : PureRegs → GInstr → Option PureExecResult} {dec dec' : SymTerm → Option Bool}
  (hext : ∀ g b, dec g = some b → dec' g = some b)
include hext

theorem ctstep_ext {c : CSt} {p : CSt × PureExecResult} (h : ctstep B iexec dec c = some p) :
    ctstep B iexec dec' c = some p := by
  unfold ctstep at h ⊢
  by_cases hx : c.exited = true
  · simp [hx] at h
  · simp only [hx, Bool.false_eq_true, ite_false] at h ⊢
    rcases hfr : c.fr with _ | ⟨f, k⟩
    · simp [hfr] at h
    · simp only [hfr] at h ⊢
      rcases hd : f.dec B with _ | st
      · cases f <;> simp [hd] at h
      · cases f <;> cases st <;> simp only [hd] at h ⊢ <;> try exact h
        all_goals
          split at h
          all_goals (first | (cases h; done) | (rename_i heq; rw [hext _ _ heq]; exact h))

theorem cstepN_ext : ∀ (n : Nat) {c c' : CSt}, cstepN B iexec dec n c = some c' → cstepN B iexec dec' n c = some c'
  | 0, _, _, h => h
  | n + 1, c, c', h => by
    simp only [cstepN] at h ⊢
    rcases hc : ctstep B iexec dec c with _ | ⟨c₁, r⟩
    · rw [hc] at h; cases h
    · rw [hc] at h; rw [ctstep_ext hext hc]; exact cstepN_ext n h

end Ext

end Sol.Tc.SymTc
