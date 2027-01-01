import Sol.Tc.GemmTraceG
import Sol.Tc.GemmLaunchG
import Sol.Tc.SymMono

/-! # The trace's writes -/

namespace Sol.Tc.GemmInstrG
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Sol.Tc.SymTc Sol.Tc.GemmRunG Sol.Tc.GemmPosG
open PtxSem.Symbolic.Reconstruct.PureCert
open Checks

variable [GK] [Checks]

theorem gemmS_late {j : Nat} (hj : j ≤ 964) : gemmS (578 * nT + j) =
    (cstepN Sol.Tc.Gemm.body iex decAllG ((578 * nT + j) % 200) (ck ((578 * nT + j) / 200))).bind
      (cdecode Sol.Tc.Gemm.body) := by
  have h : 578 * nT + j = 200 * ((578 * nT + j) / 200) + (578 * nT + j) % 200 := by omega
  unfold gemmS codedS
  conv_lhs => rw [h, cstepN_add, reach_ck _ (Nat.div_le_div_right (by omega)), Option.bind_some]

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem cta_cluster {L : Launch 𝕜} (n : Nat) : (L.cta n).cluster = L.cluster := by
  unfold Launch.cta; split <;> rfl

/-- All the trace's global writes. -/
def W_all (_ : Fin 128) : List SymGlobalWrite := (List.range (nEnd + 1)).flatMap (writesAt iex decAllG gemmS)

theorem hWc_ok (i : Fin 128) : ∀ sw ∈ W_all i, ∃ k, sw ∈ writesAt iex decAllG gemmS k := by
  intro sw h
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
  exact ⟨k, hk⟩

end Sol.Tc.GemmInstrG
