import Sol.TcK512.GemmTrG00
import Sol.TcK512.GemmTrG01
import Sol.TcK512.GemmTrG02
import Sol.TcK512.GemmTrG03
import Sol.TcK512.GemmTrG04
import Sol.TcK512.GemmTrG05
import Sol.TcK512.GemmTrG06
import Sol.TcK512.GemmTrG07
import Sol.TcK512.GemmTrG08
import Sol.TcK512.GemmTrG09
import Sol.TcK512.GemmTrG10
import Sol.TcK512.GemmTrG11
import Sol.TcK512.GemmTrG12
import Sol.TcK512.GemmTrG13
import Sol.TcK512.GemmTrG14
import Sol.TcK512.GemmTrG15
import Sol.TcK512.GemmTrG16
import Sol.TcK512.GemmTrG17
import Sol.TcK512.GemmTrG18
import Sol.TcK512.GemmTrG19
import Sol.TcK512.GemmTrG20
import Sol.TcK512.GemmTrG21
import Sol.TcK512.GemmTrG22
import Sol.TcK512.GemmTrG23
import Sol.TcK512.GemmTrG24
import Sol.TcK512.GemmTrG25
import Sol.TcK512.GemmTrG26
import Sol.TcK512.GemmTrG27

/-! # The GEMM's trace, kernel-checked

The 17 kernel-checked stretches (`stretch_00` … `stretch_27`, in `Sol.Tc.GemmTr*`) put together:
the coded trace from `cs0` reaches, after 3,276 steps, a state with nothing left to run
(`gemm_run`). `gemmS` is the trace as `TraceSim` takes it, and its four structural facts follow. -/

namespace Sol.TcK512.GemmRunG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

set_option maxRecDepth 100000

theorem stretchTab : ∀ j, j < 27 →
    stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo 200 (ck j) (ck (j + 1)) (tab j) = true := by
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
  · exact stretch_16
  · exact stretch_17
  · exact stretch_18
  · exact stretch_19
  · exact stretch_20
  · exact stretch_21
  · exact stretch_22
  · exact stretch_23
  · exact stretch_24
  · exact stretch_25
  · exact stretch_26

theorem reach_ck : ∀ j, j ≤ 27 → cstepN Sol.Tc.Gemm.body iex decAllG (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretchTab j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after 3,276 steps. -/
abbrev cEnd : CSt := cEndLG

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAllG 5588 cs0 = some cEnd ∧ cEnd.fr = [] := by
  refine ⟨?_, stretch_27.2⟩
  have hR := (stretchTabOK_eq stretch_27.1).1
  rw [show 5588 = 200 * 27 + 188 by rfl, cstepN_add, reach_ck 27 le_rfl, Option.bind_some]
  exact hR

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < 5588 → ∃ c, cstepN Sol.Tc.Gemm.body iex decAllG k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  have hj : k / 200 ≤ 27 := by omega
  have hsplit : k = 200 * (k / 200) + k % 200 := by omega
  have hst : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo (if k / 200 = 27 then 188 else 200) (ck (k / 200))
      (if k / 200 = 27 then cEndLG else ck (k / 200 + 1)) (tab (k / 200)) = true := by
    by_cases hS : k / 200 = 27
    · simp only [hS, ite_true]; exact stretch_27.1
    · simp only [hS, ite_false]; exact stretchTab _ (by omega)
  obtain ⟨_, _, hk'⟩ := stretchTabOK_eq hst
  obtain ⟨c, hc, ht⟩ := hk' (k % 200) (by split <;> omega)
  refine ⟨c, ?_, ht⟩
  rw [hsplit, cstepN_add, reach_ck _ hj, Option.bind_some]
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

end Sol.TcK512.GemmRunG

namespace Sol.TcK512.GemmRunG
open Sol.Tc
export Sol.TcK512.GemmRun (block ps K lanes shflSite KK isShfl sitesOf loopSites lsites Rec D)
end Sol.TcK512.GemmRunG
