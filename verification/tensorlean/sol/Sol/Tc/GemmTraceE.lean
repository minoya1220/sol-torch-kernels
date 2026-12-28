import Sol.Tc.CodedTraceT
import Sol.Tc.GemmTrE00
import Sol.Tc.GemmTrE01
import Sol.Tc.GemmTrE02
import Sol.Tc.GemmTrE03
import Sol.Tc.GemmTrE04
import Sol.Tc.GemmTrE05
import Sol.Tc.GemmTrE06
import Sol.Tc.GemmTrE07
import Sol.Tc.GemmTrE08
import Sol.Tc.GemmTrE09
import Sol.Tc.GemmTrE10
import Sol.Tc.GemmTrE11
import Sol.Tc.GemmTrE12
import Sol.Tc.GemmTrE13
import Sol.Tc.GemmTrE14
import Sol.Tc.GemmTrE15

/-! # The GEMM's trace on a launch with partial edge tiles, kernel-checked

The 16 kernel-checked stretches (`stretch_00` … `stretch_15`, in `Sol.Tc.GemmTrE*`) put together:
the coded trace from `cs0` reaches, after 3,199 steps, the epilogue's first store, where lanes take
different branches and the trace takes no step (`gemm_run`). `gemmS` is the trace as `TraceSimT`
takes it, with its structural facts. -/

namespace Sol.Tc.GemmRunE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

set_option maxRecDepth 100000

theorem stretchTab : ∀ j, j < 15 →
    stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo 200 (ck j) (ck (j + 1)) (tab j) = true := by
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

theorem reach_ck : ∀ j, j ≤ 15 → cstepN Sol.Tc.Gemm.body iex decAllE (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretchTab j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after 3,199 steps, at the epilogue's first store. -/
abbrev cEnd : CSt := cEndLG

/-- The length of the trace. -/
abbrev kE : Nat := 3199

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAllE kE cs0 = some cEnd ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEnd = none := by
  refine ⟨?_, stretch_15.2⟩
  have h := (stretchTabOK_eq stretch_15.1).1
  rw [show kE = 200 * 15 + 199 by rfl, cstepN_add, reach_ck 15 le_rfl, Option.bind_some]
  exact h

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < kE → ∃ c, cstepN Sol.Tc.Gemm.body iex decAllE k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  replace hk : k < 3199 := hk
  have hj : k / 200 ≤ 15 := by omega
  have hsplit : k = 200 * (k / 200) + k % 200 := by omega
  have hst : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo (if k / 200 = 15 then 199 else 200) (ck (k / 200))
      (if k / 200 = 15 then cEndLG else ck (k / 200 + 1)) (tab (k / 200)) = true := by
    by_cases h15 : k / 200 = 15
    · simp only [h15, ite_true]; exact stretch_15.1
    · simp only [h15, ite_false]; exact stretchTab _ (by omega)
  obtain ⟨_, _, hk'⟩ := stretchTabOK_eq hst
  obtain ⟨c, hc, ht⟩ := hk' (k % 200) (by split <;> omega)
  refine ⟨c, ?_, ht⟩
  rw [hsplit, cstepN_add, reach_ck _ hj, Option.bind_some]
  exact hc

/-- The GEMM's trace, as `TraceSimT` takes it. -/
def gemmS : Nat → Option TSt := codedS Sol.Tc.Gemm.body iex decAllE cs0

theorem gemmS_next : ∀ k s s' r, gemmS k = some s → tstep iex decAllE s = some (s', r) → gemmS (k + 1) = some s' :=
  codedS_next

theorem gemmS_stop : ∀ k s, gemmS k = some s → tstep iex decAllE s = none → k = kE :=
  fun _ _ hS ht => codedS_stopT gemm_run.1 gemm_run.2 hS ht

theorem gemmS_after : ∀ k, kE < k → gemmS k = none :=
  codedS_afterT gemm_run.1 gemm_run.2

theorem gemmS_kE : gemmS kE = cdecode Sol.Tc.Gemm.body cEnd :=
  codedS_atN gemm_run.1

theorem gemmS_zero : gemmS 0 = some ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩ := rfl

end Sol.Tc.GemmRunE
