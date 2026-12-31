import Sol.Tc.GemmTr16
import Sol.Tc.GemmTr00
import Sol.Tc.GemmTr01
import Sol.Tc.GemmTr02
import Sol.Tc.GemmTr03
import Sol.Tc.GemmTr04
import Sol.Tc.GemmTr05
import Sol.Tc.GemmTr06
import Sol.Tc.GemmTr07
import Sol.Tc.GemmTr08
import Sol.Tc.GemmTr09
import Sol.Tc.GemmTr10
import Sol.Tc.GemmTr11
import Sol.Tc.GemmTr12
import Sol.Tc.GemmTr13
import Sol.Tc.GemmTr14
import Sol.Tc.GemmTr15

/-! # The GEMM's trace, kernel-checked

The 17 kernel-checked stretches (`stretch_00` … `stretch_16`, in `Sol.Tc.GemmTr*`) put together:
the coded trace from `cs0` reaches, after 3,276 steps, a state with nothing left to run
(`gemm_run`). `gemmS` is the trace as `TraceSim` takes it, and its four structural facts follow. -/

namespace Sol.Tc.GemmRun
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

set_option maxRecDepth 100000

theorem stretchTab : ∀ j, j < 16 →
    stretchTabOK Sol.Tc.Gemm.body iex decAll ginfo 200 (ck j) (ck (j + 1)) (tab j) = true := by
  intro j hj
  interval_cases j
  · exact stretch_00
  · exact stretch_01
  · exact stretch_02
  · exact stretch_03
  · exact stretch_04
  · exact stretch_05
  · exact stretch_06
  · exact stretch_07
  · exact stretch_08
  · exact stretch_09
  · exact stretch_10
  · exact stretch_11
  · exact stretch_12
  · exact stretch_13
  · exact stretch_14
  · exact stretch_15

theorem reach_ck : ∀ j, j ≤ 16 → cstepN Sol.Tc.Gemm.body iex decAll (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretchTab j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after 3,276 steps. -/
abbrev cEnd : CSt := cEndL

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAll 3276 cs0 = some cEnd ∧ cEnd.fr = [] := by
  refine ⟨?_, stretch_16.2⟩
  have h76 := (stretchTabOK_eq stretch_16.1).1
  rw [show 3276 = 200 * 16 + 76 by rfl, cstepN_add, reach_ck 16 le_rfl, Option.bind_some]
  exact h76

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < 3276 → ∃ c, cstepN Sol.Tc.Gemm.body iex decAll k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  have hj : k / 200 ≤ 16 := by omega
  have hsplit : k = 200 * (k / 200) + k % 200 := by omega
  have hst : stretchTabOK Sol.Tc.Gemm.body iex decAll ginfo (if k / 200 = 16 then 76 else 200) (ck (k / 200))
      (if k / 200 = 16 then cEndL else ck (k / 200 + 1)) (tab (k / 200)) = true := by
    by_cases h16 : k / 200 = 16
    · simp only [h16, ite_true]; exact stretch_16.1
    · simp only [h16, ite_false]; exact stretchTab _ (by omega)
  obtain ⟨_, _, hk'⟩ := stretchTabOK_eq hst
  obtain ⟨c, hc, ht⟩ := hk' (k % 200) (by split <;> omega)
  refine ⟨c, ?_, ht⟩
  rw [hsplit, cstepN_add, reach_ck _ hj, Option.bind_some]
  exact hc

/-- The GEMM's trace, as `TraceSim` takes it. -/
def gemmS : Nat → Option TSt := codedS Sol.Tc.Gemm.body iex decAll cs0

theorem gemmS_next : ∀ k s s' r, gemmS k = some s → tstep iex decAll s = some (s', r) → gemmS (k + 1) = some s' :=
  codedS_next

theorem gemmS_end : ∀ k s, gemmS k = some s → tstep iex decAll s = none → s.cont = [] ∨ s.exited = true :=
  codedS_end gemm_run.1 gemm_run.2

theorem gemmS_after : ∀ k s, gemmS k = some s → tstep iex decAll s = none → ∀ k', k < k' → gemmS k' = none :=
  codedS_after gemm_run.1 gemm_run.2

theorem gemmS_exc : ∀ k s, gemmS k = some s → s.exited = true → s.cont = [] :=
  codedS_exc gemm_run.1 gemm_run.2

theorem gemmS_zero : gemmS 0 = some ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩ := rfl

end Sol.Tc.GemmRun
