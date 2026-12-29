import Sol.TcK192.GemmTrG00
import Sol.TcK192.GemmTrG01
import Sol.TcK192.GemmTrG02
import Sol.TcK192.GemmTrG03
import Sol.TcK192.GemmTrG04
import Sol.TcK192.GemmTrG05
import Sol.TcK192.GemmTrG06
import Sol.TcK192.GemmTrG07
import Sol.TcK192.GemmTrG08
import Sol.TcK192.GemmTrG09
import Sol.TcK192.GemmTrG10
import Sol.TcK192.GemmTrG11
import Sol.TcK192.GemmTrG12
import Sol.TcK192.GemmTrG13

/-! # The GEMM's trace, kernel-checked

The 17 kernel-checked stretches (`stretch_00` … `stretch_13`, in `Sol.Tc.GemmTr*`) put together:
the coded trace from `cs0` reaches, after 3,276 steps, a state with nothing left to run
(`gemm_run`). `gemmS` is the trace as `TraceSim` takes it, and its four structural facts follow. -/

namespace Sol.TcK192.GemmRunG
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

set_option maxRecDepth 100000

theorem stretchTab : ∀ j, j < 13 →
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

theorem reach_ck : ∀ j, j ≤ 13 → cstepN Sol.Tc.Gemm.body iex decAllG (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretchTab j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after 3,276 steps. -/
abbrev cEnd : CSt := cEndLG

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAllG 2698 cs0 = some cEnd ∧ cEnd.fr = [] := by
  refine ⟨?_, stretch_13.2⟩
  have hR := (stretchTabOK_eq stretch_13.1).1
  rw [show 2698 = 200 * 13 + 98 by rfl, cstepN_add, reach_ck 13 le_rfl, Option.bind_some]
  exact hR

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < 2698 → ∃ c, cstepN Sol.Tc.Gemm.body iex decAllG k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  have hj : k / 200 ≤ 13 := by omega
  have hsplit : k = 200 * (k / 200) + k % 200 := by omega
  have hst : stretchTabOK Sol.Tc.Gemm.body iex decAllG ginfo (if k / 200 = 13 then 98 else 200) (ck (k / 200))
      (if k / 200 = 13 then cEndLG else ck (k / 200 + 1)) (tab (k / 200)) = true := by
    by_cases hS : k / 200 = 13
    · simp only [hS, ite_true]; exact stretch_13.1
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

end Sol.TcK192.GemmRunG

namespace Sol.TcK192.GemmRunG
open Sol.Tc
export Sol.TcK192.GemmRun (block ps K lanes shflSite KK isShfl sitesOf loopSites lsites Rec D)
end Sol.TcK192.GemmRunG
