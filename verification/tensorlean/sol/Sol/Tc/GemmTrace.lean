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

theorem stretches : ∀ j, j < 16 → cstepN Sol.Tc.Gemm.body iex decAll 200 (ck j) = some (ck (j + 1)) := by
  intro j hj
  apply stretchOK_eq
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
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega)]
    exact stretches j (by omega)

/-- The trace's end: the state after 3,276 steps. -/
def cEnd : CSt := (cstepN Sol.Tc.Gemm.body iex decAll 76 (ck 16)).getD cs0

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAll 3276 cs0 = some cEnd ∧ cEnd.fr = [] := by
  have h16 := stretch_16
  unfold lastOK at h16
  unfold cEnd
  split at h16
  · next c hc =>
    rw [hc]
    refine ⟨?_, by simpa using h16⟩
    rw [show 3276 = 200 * 16 + 76 by rfl, cstepN_add, reach_ck 16 le_rfl]
    simpa using hc
  · cases h16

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
