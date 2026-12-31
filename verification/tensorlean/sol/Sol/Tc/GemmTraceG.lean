import Sol.Tc.GemmChecksG

/-! # The GEMM's trace, kernel-checked

The checked stretches (`stretch_ok`, `stretch_last`) put together: the coded trace from `cs0` reaches,
after `nEnd` steps, a state with nothing left to run (`gemm_run`). `gemmS` is the trace as `TraceSim`
takes it, and its four structural facts follow. -/

namespace Sol.Tc.GemmRunG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Checks

variable [GK] [Checks]

theorem reach_ck : ∀ j, j ≤ nEnd / 200 → cstepN Sol.Tc.Gemm.body iex decAllG (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretch_ok j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after `nEnd` steps. -/
abbrev cEnd : CSt := cEndLG

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAllG nEnd cs0 = some cEnd ∧ cEnd.fr = [] := by
  refine ⟨?_, cEnd_fr⟩
  have h := (stretchTabOK_eq stretch_last).1
  conv_lhs => rw [show nEnd = 200 * (nEnd / 200) + nEnd % 200 by omega, cstepN_add, reach_ck _ le_rfl, Option.bind_some]
  exact h

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < nEnd → ∃ c, cstepN Sol.Tc.Gemm.body iex decAllG k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  have hst : ∃ n c', k % 200 < n ∧ stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo n (ck (k / 200)) c'
      (tab (k / 200)) = true := by
    by_cases h : k / 200 < nEnd / 200
    · exact ⟨200, _, Nat.mod_lt _ (by omega), stretch_ok _ h⟩
    · rw [show k / 200 = nEnd / 200 by omega]
      exact ⟨nEnd % 200, _, by omega, stretch_last⟩
  obtain ⟨n, c', hn, hst⟩ := hst
  obtain ⟨_, _, hk'⟩ := stretchTabOK_eq hst
  obtain ⟨c, hc, ht⟩ := hk' (k % 200) hn
  refine ⟨c, ?_, ht⟩
  conv_lhs => rw [show k = 200 * (k / 200) + k % 200 by omega, cstepN_add, reach_ck _ (by omega), Option.bind_some]
  exact hc

/-- The GEMM's trace, as `TraceSim` takes it. -/
def gemmS : Nat → Option TSt := codedS Sol.Tc.Gemm.body iex decAllG cs0

theorem gemmS_next : ∀ k s s' r, gemmS k = some s → tstep iex decAllG s = some (s', r) → gemmS (k + 1) = some s' :=
  codedS_next

theorem gemmS_end : ∀ k s, gemmS k = some s → tstep iex decAllG s = none → s.cont = [] ∨ s.exited = true :=
  codedS_end gemm_run.1 gemm_run.2

theorem gemmS_after : ∀ k s, gemmS k = some s → tstep iex decAllG s = none → ∀ k', k < k' → gemmS k' = none :=
  codedS_after gemm_run.1 gemm_run.2

theorem gemmS_exc : ∀ k s, gemmS k = some s → s.exited = true → s.cont = [] :=
  codedS_exc gemm_run.1 gemm_run.2

theorem gemmS_zero : gemmS 0 = some ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩ := rfl

end Sol.Tc.GemmRunG

