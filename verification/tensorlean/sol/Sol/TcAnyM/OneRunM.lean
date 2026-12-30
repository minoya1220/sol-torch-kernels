import Sol.TcAnyM.OneExecM
import Sol.TcAnyM.ZeroM
import Sol.TcAnyM.P.P_00
import Sol.TcAnyM.P.P_01
import Sol.TcAnyM.P.P_02
import Sol.TcAnyM.P.P_03
import Sol.TcAnyM.P.P_04
import Sol.TcAnyM.P.P_05
import Sol.TcAnyM.P.P_06
import Sol.TcAnyM.P.P_07
import Sol.TcAnyM.P.P_08
import Sol.TcAnyM.P.P_09
import Sol.TcAnyM.P.P_10
import Sol.TcAnyM.P.P_11
import Sol.TcAnyM.P.P_12
import Sol.TcAnyM.P.P_13
import Sol.TcAnyM.P.P_14
import Sol.TcAnyM.P.P_15
import Sol.TcAnyM.P.P_16
import Sol.TcAnyM.P.P_17
import Sol.TcAnyM.P.P_18
import Sol.TcAnyM.P.P_19
import Sol.TcAnyM.P.P_20

/-! # The whole T-tile run with one executor

From the start to the exit, the T-tile run steps with the extended tables and the store table of
`T0` tiles extended `m` multiples, deciding for `T` tiles. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

theorem pre_4134 : preW 4134 cs0 s4134 = true := by
  rw [← ck0_eq]
  have h := preW_append p_00 (preW_append p_01 (preW_append p_02 (preW_append p_03 (preW_append p_04
    (preW_append p_05 (preW_append p_06 (preW_append p_07 (preW_append p_08 (preW_append p_09
    (preW_append p_10 (preW_append p_11 (preW_append p_12 (preW_append p_13 (preW_append p_14
    (preW_append p_15 (preW_append p_16 (preW_append p_17 (preW_append p_18 (preW_append p_19 p_20)))))))))))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 +
    (200 + (200 + (200 + (200 + (200 + (200 + 134))))))))))))))))))) = 4134 from rfl] at h
  exact h

theorem pre_2400 : preW 2400 cs0 (ck 12) = true := by
  rw [← ck0_eq]
  have h := preW_append p_00 (preW_append p_01 (preW_append p_02 (preW_append p_03 (preW_append p_04
    (preW_append p_05 (preW_append p_06 (preW_append p_07 (preW_append p_08 (preW_append p_09
    (preW_append p_10 p_11))))))))))
  rw [show 200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + (200 + 200)))))))))) = 2400
    from rfl] at h
  exact h

/-- A checked stretch of trips, the right side with any store table. -/
theorem trip_of_walkC {T n : Nat} (s : List (Nat × SymTerm × SymTerm)) (h9 : 9 ≤ T) (h4 : T ≤ 1003)
    (hM : Mroom M) (hm : m ≤ Mmax) (hT : 3 * m + 8 ≤ T) {a a' b : CSt} (hw : walkOKM n a a' = true)
    (h : CRel (TripRel m) a b) :
    ∃ b', cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) n b = some b' ∧ CRel (TripRel m) a' b' := by
  obtain ⟨hN, hW⟩ := walkOKM_sound (M := M) h9 h4 hw
  refine cstepN_simW3 (W := WokM) ?_ ?_ n hW h hN
  · intro f k a b gi r hWc hf hR ha
    simp only [WokM, stepOKAtM, Bool.not_false, Bool.true_and, hf] at hWc
    rw [iexC_TLy (instrOKM_notStw hWc)]
    exact instrOKM_sound hWc hM hm hR ha
  · intro f k a b g s₁ s₂ hWc hf hR
    simp only [WokM, stepOKAtM, Bool.not_false, Bool.true_and, hf] at hWc
    exact guardOKM_sound hWc hR hT h4

/-- The steady trips with one executor. -/
theorem steadyC {T M : Nat} (s : List (Nat × SymTerm × SymTerm)) (h9 : 9 ≤ T) (h4 : T ≤ 1003) (hM : Mroom M) :
    ∀ m, 0 ≤ m → 3 * m + 5 ≤ T →
      ∃ b, cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) (2400 + 1734 * m) cs0 = some b ∧
        CRel (TripRel m) (ck 12) b
  | 0, _, _ => ⟨ck 12, preW_sound s h9 h4 pre_2400, cRel_zero⟩
  | 1, _, _ => ⟨s4134, preW_sound s h9 h4 pre_4134, base_relM⟩
  | m + 2, _, hT => by
    obtain ⟨b, hb, hr⟩ := steadyC s h9 h4 hM (m + 1) (by omega) (by omega)
    obtain ⟨b', hb', hr'⟩ := trip_of_walkC (m := m + 1) s h9 h4 hM (by unfold Mmax; omega) (by omega)
      walkM_trips hr
    refine ⟨b', ?_, cRel_comp (base_relM) hr'⟩
    rw [show 2400 + 1734 * (m + 2) = (2400 + 1734 * (m + 1)) + 1734 by ring, cstepN_add, hb]
    exact hb'

/-- `T0 + 3m` tiles, `m ≥ 1`: the whole run with one executor, its exit related to the `T0` exit. -/
theorem gemm_one_large {T M m T0 : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) :
    ∃ e, cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwExt m (stwOf T0)))) (decS T) (4134 + 1734 * m + nOf T0) cs0 =
        some e ∧ e.exited = true ∧ CRel (TripRel m) (endOf T0) e := by
  have h9 : 9 ≤ T0 := by omega
  obtain ⟨b0, hb0, hr0⟩ := steadyC (stwExt m (stwOf T0)) (T := T) (by omega) (by omega) hM m hm (by omega)
  obtain ⟨b, hb, hr⟩ := trip_of_walkC (m := m) (stwExt m (stwOf T0)) (T := T) (by omega) (by omega) hM
    (by unfold Mmax; omega) (by omega) walkM_trips hr0
  obtain ⟨-, e, he, hre⟩ := drain_of_walk (m := m) (M := M) (T0 := T0) h9 (by omega) hM
    (by unfold Mmax; omega) (drainW_of hT0) hr
  subst hT
  refine ⟨e, ?_, by rw [← hre.2.1]; exact endOf_exited hT0, hre⟩
  rw [show 4134 + 1734 * m + nOf T0 = ((2400 + 1734 * m) + 1734) + nOf T0 by ring, cstepN_add, cstepN_add, hb0]
  simp only [Option.bind_some, hb, he]

/-- 9, 10 or 11 tiles: the whole run with one executor. -/
theorem gemm_one_small {T M : Nat} (hT : T = 9 ∨ T = 10 ∨ T = 11) :
    cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwOf T))) (decS T) (4134 + nOf T) cs0 = some (endOf T) ∧
      (endOf T).exited = true := by
  refine ⟨?_, endOf_exited hT⟩
  rw [cstepN_add, preW_sound (stwOf T) (by omega) (by omega) pre_4134]
  simp only [Option.bind_some]
  exact (walkDM_sound (M := M) (drainW_of hT)).1

end Sol.TcAnyM
