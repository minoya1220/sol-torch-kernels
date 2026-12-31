import Sol.TcAnyM.BaseM
import Sol.TcAnyM.ZeroM
import Sol.TcAnyM.W.W12
import Sol.TcAnyM.W.W13
import Sol.TcAnyM.W.W14
import Sol.TcAnyM.W.W15
import Sol.TcAnyM.W.W16
import Sol.TcAnyM.W.W17
import Sol.TcAnyM.W.W18
import Sol.TcAnyM.W.W19
import Sol.TcAnyM.W.W20
import Sol.TcAnyS.W.TripX

/-! # All steady trips, for every tile count

For `T` tiles (`9 ≤ T ≤ 1003`, so `K = 64 T`), with the tables extended to `M` occurrences, the
trace reaches the start of trip `2 + 3 m` for every `m ≥ 1` with `3 m + 5 ≤ T`, and the state there is
the state at trip 2 under `TripRel m`: the loop's tensor-core values renamed by `768 m` places, the
trip register and loop counter `3 m` on, the column offset `192 m` on, the global offset and the copy
addresses `384 m` on, the K-term registers and the K guards `3 m` on, the accumulators accumulators.
Each step is one kernel-checked run of trips 2 to 4 (1734 steps) composed with the relation. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

theorem walkM_trips : walkOKM 1734 (ck 12) s4134 = true := by
  have h := walkOKM_append walkM_12 (walkOKM_append walkM_13 (walkOKM_append walkM_14
    (walkOKM_append walkM_15 (walkOKM_append walkM_16 (walkOKM_append walkM_17 (walkOKM_append walkM_18
      (walkOKM_append walkM_19 walkM_20)))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + 134))))))) = 1734 from rfl] at h
  exact h

theorem steady {T M : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (hM : Mroom M) :
    ∀ m, 0 ≤ m → 3 * m + 5 ≤ T →
      ∃ b, cstepN Sol.Tc.Gemm.body (iexX M) (decS T) (2400 + 1734 * m) cs0 = some b ∧
        CRel (TripRel m) (ck 12) b
  | 0, _, _ => ⟨ck 12, (trip_from_start_X M h9 h4).1, cRel_zero⟩
  | 1, _, _ => ⟨s4134, (trip_from_start_X M h9 h4).2.1, base_relM⟩
  | m + 2, _, hT => by
    obtain ⟨b, hb, hr⟩ := steady h9 h4 hM (m + 1) (by omega) (by omega)
    obtain ⟨-, b', hb', hr'⟩ := trip_of_walkM (m := m + 1) h9 h4 hM (by unfold Mmax; omega) (by omega)
      walkM_trips hr
    refine ⟨b', ?_, cRel_comp (base_relM) hr'⟩
    rw [show 2400 + 1734 * (m + 2) = (2400 + 1734 * (m + 1)) + 1734 by ring, cstepN_add, hb]
    exact hb'

end Sol.TcAnyM
