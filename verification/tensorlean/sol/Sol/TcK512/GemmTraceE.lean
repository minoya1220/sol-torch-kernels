import Sol.TcK512.GemmTrE00
import Sol.TcK512.GemmTrE01
import Sol.TcK512.GemmTrE02
import Sol.TcK512.GemmTrE03
import Sol.TcK512.GemmTrE04
import Sol.TcK512.GemmTrE05
import Sol.TcK512.GemmTrE06
import Sol.TcK512.GemmTrE07
import Sol.TcK512.GemmTrE08
import Sol.TcK512.GemmTrE09
import Sol.TcK512.GemmTrE10
import Sol.TcK512.GemmTrE11
import Sol.TcK512.GemmTrE12
import Sol.TcK512.GemmTrE13
import Sol.TcK512.GemmTrE14
import Sol.TcK512.GemmTrE15
import Sol.TcK512.GemmTrE16
import Sol.TcK512.GemmTrE17
import Sol.TcK512.GemmTrE18
import Sol.TcK512.GemmTrE19
import Sol.TcK512.GemmTrE20
import Sol.TcK512.GemmTrE21
import Sol.TcK512.GemmTrE22
import Sol.TcK512.GemmTrE23
import Sol.TcK512.GemmTrE24
import Sol.TcK512.GemmTrE25
import Sol.TcK512.GemmTrE26
import Sol.TcK512.GemmTrE27
import Sol.Tc.CodedTraceT

/-! # The GEMM's trace on a launch with partial edge tiles, kernel-checked

The 16 kernel-checked stretches (`stretch_00` … `stretch_27`, in `Sol.Tc.GemmTrE*`) put together:
the coded trace from `cs0` reaches, after 3,199 steps, the epilogue's first store, where lanes take
different branches and the trace takes no step (`gemm_run`). `gemmS` is the trace as `TraceSimT`
takes it, with its structural facts. -/

namespace Sol.TcK512.GemmRunE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

set_option maxRecDepth 100000

theorem stretchTab : ∀ j, j < 27 →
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

theorem reach_ck : ∀ j, j ≤ 27 → cstepN Sol.Tc.Gemm.body iex decAllE (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretchTab j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after 3,199 steps, at the epilogue's first store. -/
abbrev cEnd : CSt := cEndLE

/-- The length of the trace. -/
abbrev kE : Nat := 5511

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAllE kE cs0 = some cEnd ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEnd = none := by
  refine ⟨?_, stretch_27.2⟩
  have h := (stretchTabOK_eq stretch_27.1).1
  rw [show kE = 200 * 27 + 111 by rfl, cstepN_add, reach_ck 27 le_rfl, Option.bind_some]
  exact h

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < kE → ∃ c, cstepN Sol.Tc.Gemm.body iex decAllE k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  replace hk : k < 5511 := hk
  have hj : k / 200 ≤ 27 := by omega
  have hsplit : k = 200 * (k / 200) + k % 200 := by omega
  have hst : stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo (if k / 200 = 27 then 111 else 200) (ck (k / 200))
      (if k / 200 = 27 then cEndLE else ck (k / 200 + 1)) (tab (k / 200)) = true := by
    by_cases hS : k / 200 = 27
    · simp only [hS, ite_true]; exact stretch_27.1
    · simp only [hS, ite_false]; exact stretchTab _ (by omega)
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

end Sol.TcK512.GemmRunE
