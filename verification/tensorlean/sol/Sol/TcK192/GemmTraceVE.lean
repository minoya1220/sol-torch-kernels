import Sol.TcK192.GemmTailE0
import Sol.TcK192.GemmTailE1

/-! # The GEMM's per-thread traces on a launch with partial edge tiles

Choice `m` of the store branches' answers gives a whole trace (`gemmSV m`): the shared one
(`gemm_run`) to step 3,199, then choice `m`'s tail (`tailOK`) to the kernel's `ret`. A thread follows
the trace of its own answers. Here: each one's structural facts, and its table of places. -/

namespace Sol.TcK192.GemmRunE
open Sol.Tc
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc

theorem tailOK_all {m : Nat} (hm : m < 16) : tailOK m = true := by
  by_cases h : m < 8
  · exact tailOK_0 m (by omega) h
  · exact tailOK_1 m (by omega) hm

theorem decV_ext (m : Nat) : ∀ g b, decAllE g = some b → decV m g = some b := by
  intro g b h
  simp [decV, decL, h]

/-- Choice `m`'s trace's length. -/
abbrev endV (m : Nat) : Nat := kE + lenV m

section
variable {m : Nat} (hm : m < 16)
include hm

theorem tailV : stretchTabOK Sol.Tc.Gemm.body iex (decV m) ginfo (lenV m) cEndLE (cEndV m) (tabV m) = true ∧
    (cEndV m).fr = [] := by
  have h := tailOK_all hm
  simp only [tailOK, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h

theorem runV : cstepN Sol.Tc.Gemm.body iex (decV m) (endV m) cs0 = some (cEndV m) ∧ (cEndV m).fr = [] := by
  refine ⟨?_, (tailV hm).2⟩
  rw [endV, cstepN_add, cstepN_ext (decV_ext m) kE gemm_run.1, Option.bind_some]
  exact (stretchTabOK_eq (tailV hm).1).1

/-- The place table of choice `m`'s trace: the shared one before step 3,199, the tail's after. -/
def tabAtV (m k : Nat) : Option ((Nat × Nat) × List Frame × Option Int × Option Int) :=
  if k < kE then (tab (k / 200))[k % 200]? else (tabV m)[k - kE]?

theorem gemm_tabV : ∀ k, k < endV m → ∃ c, cstepN Sol.Tc.Gemm.body iex (decV m) k cs0 = some c ∧
    tabAtV m k = some (ginfo c) := by
  intro k hk
  by_cases hkE : k < kE
  · obtain ⟨c, hc, ht⟩ := gemm_tab k hkE
    exact ⟨c, cstepN_ext (decV_ext m) k hc, by simp [tabAtV, hkE, ht]⟩
  · obtain ⟨_, _, hk'⟩ := stretchTabOK_eq (tailV hm).1
    obtain ⟨c, hc, ht⟩ := hk' (k - kE) (by simp only [endV] at hk; omega)
    refine ⟨c, ?_, by simp [tabAtV, hkE, ht]⟩
    rw [show k = kE + (k - kE) by omega, cstepN_add, cstepN_ext (decV_ext m) kE gemm_run.1, Option.bind_some]
    exact hc

end

/-- Choice `m`'s trace, as `traceSim` takes it. -/
def gemmSV (m : Nat) : Nat → Option TSt := codedS Sol.Tc.Gemm.body iex (decV m) cs0

theorem gemmSV_next (m : Nat) : ∀ k s s' r, gemmSV m k = some s → tstep iex (decV m) s = some (s', r) →
    gemmSV m (k + 1) = some s' :=
  codedS_next

section
variable {m : Nat} (hm : m < 16)
include hm

theorem gemmSV_end : ∀ k s, gemmSV m k = some s → tstep iex (decV m) s = none → s.cont = [] ∨ s.exited = true :=
  codedS_end (runV hm).1 (runV hm).2

theorem gemmSV_after : ∀ k s, gemmSV m k = some s → tstep iex (decV m) s = none → ∀ k', k < k' → gemmSV m k' = none :=
  codedS_after (runV hm).1 (runV hm).2

theorem gemmSV_exc : ∀ k s, gemmSV m k = some s → s.exited = true → s.cont = [] :=
  codedS_exc (runV hm).1 (runV hm).2

theorem gemmSV_stop {k : Nat} {s : TSt} (hS : gemmSV m k = some s) (ht : tstep iex (decV m) s = none) :
    k = endV m ∧ s.cont = [] :=
  codedS_stop (runV hm).1 (runV hm).2 hS ht

end

theorem gemmSV_zero (m : Nat) : gemmSV m 0 = some ⟨[Sol.Tc.Gemm.body], initPureRegs0, false⟩ := rfl

end Sol.TcK192.GemmRunE

namespace Sol.TcK192.GemmRunE
open Sol.Tc
export Sol.TcK192.GemmRun (block ps K lanes shflSite KK isShfl sitesOf loopSites lsites Rec D)
end Sol.TcK192.GemmRunE
