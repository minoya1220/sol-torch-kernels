import Sol.Tc.GemmChecksE
import Sol.Tc.GemmChecksG
import Sol.Tc.CodedTraceT

/-! # The GEMM's trace on a launch with partial edge tiles, kernel-checked

The 16 kernel-checked stretches (`stretch_00` … `stretch_15`, in `Sol.Tc.GemmTrE*`) put together:
the coded trace from `cs0` reaches, after 3,199 steps, the epilogue's first store, where lanes take
different branches and the trace takes no step (`gemm_run`). `gemmS` is the trace as `TraceSimT`
takes it, with its structural facts. -/

namespace Sol.Tc.GemmRunE
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc
open Sol.Tc.GemmRunG (GK nT ldmPosL mmaPosL ldTab cpaKeyL ldKeyL srcLT rowTG wrT)
open Checks (nT_ge nT_le KK_eq nH_le)
open ChecksE

variable [GK] [Checks] [GKE] [ChecksE]

set_option maxRecDepth 100000

theorem reach_ck : ∀ j, j ≤ kE / 200 → cstepN Sol.Tc.Gemm.body iex decAllE (200 * j) cs0 = some (ck j)
  | 0, _ => by rw [cstEq_eq ck_zero]; rfl
  | j + 1, hj => by
    have h := (stretchTabOK_eq (stretch_ok j (by omega))).1
    rw [show 200 * (j + 1) = 200 * j + 200 by ring, cstepN_add, reach_ck j (by omega), Option.bind_some]
    exact h

/-- The trace's end: the state after 3,199 steps, at the epilogue's first store. -/
abbrev cEnd : CSt := cEndLE

theorem gemm_run : cstepN Sol.Tc.Gemm.body iex decAllE kE cs0 = some cEnd ∧
    ctstep Sol.Tc.Gemm.body iex decAllE cEnd = none := by
  refine ⟨?_, stretch_stop⟩
  have h := (stretchTabOK_eq stretch_last).1
  conv_lhs => rw [show kE = 200 * (kE / 200) + kE % 200 by omega, cstepN_add, reach_ck _ le_rfl, Option.bind_some]
  exact h

/-- The table of the trace's places: entry `k` is `ginfo` of the state after `k` steps. -/
theorem gemm_tab : ∀ k, k < kE → ∃ c, cstepN Sol.Tc.Gemm.body iex decAllE k cs0 = some c ∧
    (tab (k / 200))[k % 200]? = some (ginfo c) := by
  intro k hk
  have hst : ∃ n c', k % 200 < n ∧ stretchTabOK Sol.Tc.Gemm.body iex decAllE ginfo n (ck (k / 200)) c'
      (tab (k / 200)) = true := by
    by_cases h : k / 200 < kE / 200
    · exact ⟨200, _, Nat.mod_lt _ (by omega), stretch_ok _ h⟩
    · rw [show k / 200 = kE / 200 by omega]
      exact ⟨kE % 200, _, by omega, stretch_last⟩
  obtain ⟨n, c', hn, hst⟩ := hst
  obtain ⟨_, _, hk'⟩ := stretchTabOK_eq hst
  obtain ⟨c, hc, ht⟩ := hk' (k % 200) hn
  refine ⟨c, ?_, ht⟩
  conv_lhs => rw [show k = 200 * (k / 200) + k % 200 by omega, cstepN_add, reach_ck _ (by omega), Option.bind_some]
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
