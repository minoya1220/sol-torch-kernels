import Sol.TcAnyM.Steady
import Sol.TcAnyM.DrainAll
import Sol.TcAnyM.WritesM

/-! # The GEMM trace for every tile count from 9 to 1000, start to exit

For `T` tiles (`K = 64 T`), write `T = T0 + 3m` with `T0` in 9, 10, 11. The trace runs from the start
to trip 5 plus `3m` trips with the tables extended to `M` occurrences, then drains to its exit with
the store table of `T0` tiles extended `m` multiples. Its exit state is the `T0` trace's exit state
under the relation: tensor-core values renamed by `768 m` places, counters and offsets `3m` trips
on, every accumulator's chain and every packed pair of chains extended by `3m` trips. For `T` in 9,
10, 11 the run is the recorded drain itself. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The store table of the drain for `T0` tiles. -/
def stwOf : Nat → List (Nat × SymTerm × SymTerm)
  | 9 => stw9
  | 10 => stw10
  | _ => stw11

/-- The drain's length for `T0` tiles, from trip 5. -/
def nOf : Nat → Nat
  | 9 => 2032
  | 10 => 2610
  | _ => 3188

/-- The exit state of the trace for `T0` tiles. -/
def endOf : Nat → CSt
  | 9 => endD9.2
  | 10 => endD10.2
  | _ => endD11.2

theorem drainW_of {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) :
    walkDM (stwOf T0) T0 (nOf T0) s4134 (endOf T0) = true := by
  rcases h with rfl | rfl | rfl
  · exact drainW9
  · exact drainW10
  · exact drainW11

set_option maxRecDepth 100000 in
theorem endOf_exited {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : (endOf T0).exited = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- `T0 + 3m` tiles, `m ≥ 1`: start to exit, the exit related to the `T0` exit. -/
theorem gemm_run_large {T M m T0 : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) :
    ∃ b, cstepN Sol.Tc.Gemm.body (iexX M) (decS T) (4134 + 1734 * m) cs0 = some b ∧
      ∃ e, cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwExt m (stwOf T0)))) (decS T) (nOf T0) b = some e ∧
        e.exited = true ∧ CRel (TripRel m) (endOf T0) e := by
  have h9 : 9 ≤ T0 := by omega
  obtain ⟨b0, hb0, hr0⟩ := steady (T := T) (by omega) (by omega) hM m hm (by omega)
  obtain ⟨-, b, hb, hr⟩ := trip_of_walkM (m := m) (T := T) (by omega) (by omega) hM (by unfold Mmax; omega)
    (by omega) walkM_trips hr0
  refine ⟨b, ?_, ?_⟩
  · rw [show 4134 + 1734 * m = (2400 + 1734 * m) + 1734 by ring, cstepN_add, hb0]
    exact hb
  · obtain ⟨-, e, he, hre⟩ := drain_of_walk (m := m) (M := M) (T0 := T0) h9 (by omega) hM
      (by unfold Mmax; omega) (drainW_of hT0) hr
    subst hT
    exact ⟨e, he, by rw [← hre.2.1]; exact endOf_exited hT0, hre⟩

/-- 9, 10 or 11 tiles: start to exit. -/
theorem gemm_run_small {T M : Nat} (hT : T = 9 ∨ T = 10 ∨ T = 11) :
    cstepN Sol.Tc.Gemm.body (iexX M) (decS T) 4134 cs0 = some s4134 ∧
      cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwOf T))) (decS T) (nOf T) s4134 = some (endOf T) ∧
      (endOf T).exited = true :=
  ⟨(trip_from_start_X M (by omega) (by omega)).2.1, (walkDM_sound (M := M) (drainW_of hT)).1, endOf_exited hT⟩

/-- Every tile count from 9 to 1000 runs from the start to an exit. -/
theorem gemm_run_exits {T M : Nat} (hM : Mroom M) (h9 : 9 ≤ T) (h4 : T ≤ 1000) :
    ∃ n b s e, cstepN Sol.Tc.Gemm.body (iexX M) (decS T) n cs0 = some b ∧
      cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) (nOf (9 + (T - 9) % 3)) b = some e ∧
      e.exited = true := by
  have hT0 : 9 + (T - 9) % 3 = 9 ∨ 9 + (T - 9) % 3 = 10 ∨ 9 + (T - 9) % 3 = 11 := by omega
  rcases Nat.lt_or_ge T 12 with hs | hl
  · have hT : T = 9 ∨ T = 10 ∨ T = 11 := by omega
    have e : 9 + (T - 9) % 3 = T := by omega
    rw [e]
    obtain ⟨h1, h2, h3⟩ := gemm_run_small (M := M) hT
    exact ⟨_, _, _, _, h1, h2, h3⟩
  · obtain ⟨b, hb, e, he, hx, -⟩ := gemm_run_large (m := (T - 9) / 3) hM hT0 (by omega) (by omega) h4
    exact ⟨_, _, _, _, hb, he, hx⟩

/-- `T0 + 3m` tiles, `m ≥ 1`: the drain writes the same global terms as the `T0` drain from trip 5. -/
theorem gemm_writes_large {T M m T0 : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) :
    ∃ b, cstepN Sol.Tc.Gemm.body (iexX M) (decS T) (4134 + 1734 * m) cs0 = some b ∧
      ∃ ws, cstepNW Sol.Tc.Gemm.body (iexC (TLy M (stwOf T0))) (decS T0) (nOf T0) s4134 = some (endOf T0, ws) ∧
        ∃ e, cstepNW Sol.Tc.Gemm.body (iexC (TLy M (stwExt m (stwOf T0)))) (decS T) (nOf T0) b = some (e, ws) ∧
          CRel (TripRel m) (endOf T0) e := by
  have h9 : 9 ≤ T0 := by omega
  obtain ⟨b0, hb0, hr0⟩ := steady (T := T) (by omega) (by omega) hM m hm (by omega)
  obtain ⟨-, b, hb, hr⟩ := trip_of_walkM (m := m) (T := T) (by omega) (by omega) hM (by unfold Mmax; omega)
    (by omega) walkM_trips hr0
  refine ⟨b, ?_, ?_⟩
  · rw [show 4134 + 1734 * m = (2400 + 1734 * m) + 1734 by ring, cstepN_add, hb0]
    exact hb
  · obtain ⟨ws, hl, e, he, hre⟩ := drain_of_walkW (m := m) (M := M) (T0 := T0) h9 (by omega) hM
      (by unfold Mmax; omega) (drainW_of hT0) hr
    subst hT
    exact ⟨ws, hl, e, he, hre⟩

end Sol.TcAnyM

namespace Sol.TcAnyM
open Sol.TcAnyS.K PtxSem.Symbolic Sol.TcKS.GemmRunG PtxSem.Symbolic.Reconstruct.PureCert

/-- Cross-check: the 10-tile store table extended two multiples is the 16-tile run's recorded table. -/
def stw16B : Bool :=
  (stwExt 2 stw10).length == TL.stw.length &&
    (List.zip (stwExt 2 stw10) TL.stw).all fun (x, y) => x.1 == y.1 && symTermEq x.2.1 y.2.1 && symTermEq x.2.2 y.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stw16_ok : stw16B = true := by decide +kernel

end Sol.TcAnyM
