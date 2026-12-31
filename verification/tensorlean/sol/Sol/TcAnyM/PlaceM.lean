import Sol.TcAnyM.OneRunM
import Sol.TcAnyM.PosM

/-! # The T-tile run by place

Each step `k` of the T-tile run (one executor) stands, under the relation, for a step of a recorded
run: below step 4134 the 16-tile run itself; in steady stretch `i` (from step `2400 + 1734 i`) the
16-tile run's step `2400 + j`, with `TripRel i`; in the drain the `T0` drain's step `j`, with `TripRel m`.
Frames and exit flags are equal there, so what each place runs is read off the recorded runs. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

/-- The T-tile run with one executor. -/
def runT (M T T0 m : Nat) (k : Nat) : Option CSt :=
  cstepN Sol.Tc.Gemm.body (iexC (TLy M (stwExt m (stwOf T0)))) (decS T) k cs0

/-- The 16-tile recorded run. -/
def rec16 (k : Nat) : Option CSt := cstepN Sol.Tc.Gemm.body iex (decS 16) k cs0

/-- The `T0` drain from trip 5. -/
def recD (T0 j : Nat) : Option CSt := cstepN Sol.Tc.Gemm.body (iexL (stwOf T0)) (decS T0) j s4134

/-- Inside a checked stretch of trips, every step, the right side with any store table. -/
theorem tripsC_at {T n : Nat} (s : List (Nat × SymTerm × SymTerm)) (h9 : 9 ≤ T) (h4 : T ≤ 1003)
    (hM : Mroom M) (hm : m ≤ Mmax) (hT : 3 * m + 8 ≤ T) {a a' b : CSt} (hw : walkOKM n a a' = true)
    (h : CRel (TripRel m) a b) {j : Nat} (hj : j ≤ n) {c : CSt}
    (hc : cstepN Sol.Tc.Gemm.body (iexX M) (decS T) j a = some c) :
    ∃ c', cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) j b = some c' ∧ CRel (TripRel m) c c' := by
  obtain ⟨-, hW⟩ := walkOKM_sound (M := M) h9 h4 hw
  refine cstepN_simW3 (W := WokM) ?_ ?_ j (fun k hk c hc => hW k (by omega) c hc) h hc
  · intro f k a b gi r hWc hf hR ha
    simp only [WokM, stepOKAtM, Bool.not_false, Bool.true_and, hf] at hWc
    rw [iexC_TLy (instrOKM_notStw hWc)]
    exact instrOKM_sound hWc hM hm hR ha
  · intro f k a b g s₁ s₂ hWc hf hR
    simp only [WokM, stepOKAtM, Bool.not_false, Bool.true_and, hf] at hWc
    exact guardOKM_sound hWc hR hT h4

theorem cstepN_det {B : Stmt} {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool}
    {n : Nat} {a b c : CSt} (h1 : cstepN B e d n a = some b) (h2 : cstepN B e d n a = some c) : b = c := by
  rw [h1] at h2; injection h2

/-- One step the start's check passes: the same under one executor and any tile count. -/
theorem preStep_one {T : Nat} (s : List (Nat × SymTerm × SymTerm)) (h9 : 9 ≤ T) (h4 : T ≤ 1003) {a a' : CSt}
    {r : PureExecResult} (h0 : preStepB a = true) (hst : ctstep Sol.Tc.Gemm.body iex (decS 16) a = some (a', r)) :
    ctstep Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) a = some (a', r) := by
  have hst1 : ctstep Sol.Tc.Gemm.body (iexC (TLy M s)) (decS 16) a = some (a', r) := by
    refine ctstep_mono_at (fun f k gi hfr hd r' hr => ?_) hst
    have hn : notStw gi = true := by
      simp only [preStepB, Bool.and_eq_true, hfr, hd] at h0; exact h0.2
    rw [iexC_TLy hn]; exact iex_le_iexX M hr
  rw [ctstep_dec_at (d₂ := decS 16)]
  · exact hst1
  · intro g hg
    unfold headGuard at hg
    simp only [preStepB, Bool.and_eq_true] at h0
    split at hg
    · rename_i f k hfr
      rw [hfr] at h0
      split at hg
      · rename_i g' s₁ s₂ he
        simp only [he, Option.some.injEq] at hg h0
        subst hg
        exact guardSafe_sound h0.2 h9 h4
      · cases hg
    · cases hg

theorem preW_at {T : Nat} (s : List (Nat × SymTerm × SymTerm)) (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    ∀ {n : Nat} {a b : CSt}, preW n a b = true → ∀ j ≤ n,
      ∃ c, cstepN Sol.Tc.Gemm.body iex (decS 16) j a = some c ∧
        cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T) j a = some c
  | 0, a, b, _, j, hj => by obtain rfl : j = 0 := by omega
                            exact ⟨a, rfl, rfl⟩
  | n + 1, a, b, h, 0, _ => ⟨a, rfl, rfl⟩
  | n + 1, a, b, h, j + 1, hj => by
    simp only [preW, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      obtain ⟨c, hc1, hc2⟩ := preW_at s h9 h4 h j (by omega)
      exact ⟨c, by simp [cstepN, hst, hc1], by simp [cstepN, preStep_one s h9 h4 h0 hst, hc2]⟩
    · cases h

/-- Below step 4134: the 16-tile run's state itself. -/
theorem place_pre {T T0 m k : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (hk : k ≤ 4134) :
    ∃ c, rec16 k = some c ∧ runT M T T0 m k = some c :=
  preW_at (stwExt m (stwOf T0)) h9 h4 pre_4134 k hk

theorem walkOKM_at {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    ∀ {n : Nat} {a b : CSt}, walkOKM n a b = true → ∀ j ≤ n,
      ∃ c, cstepN Sol.Tc.Gemm.body iex (decS 16) j a = some c ∧
        cstepN Sol.Tc.Gemm.body (iexX M) (decS T) j a = some c
  | 0, a, b, _, j, hj => by obtain rfl : j = 0 := by omega
                            exact ⟨a, rfl, rfl⟩
  | n + 1, a, b, h, 0, _ => ⟨a, rfl, rfl⟩
  | n + 1, a, b, h, j + 1, hj => by
    simp only [walkOKM, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      obtain ⟨c, hc1, hc2⟩ := walkOKM_at h9 h4 h j (by omega)
      exact ⟨c, by simp [cstepN, hst, hc1], by simp [cstepN, ctstep_T (M := M) h9 h4 h0 hst, hc2]⟩
    · cases h

theorem walkDM_at {s : List (Nat × SymTerm × SymTerm)} {T0 : Nat} :
    ∀ {n : Nat} {a b : CSt}, walkDM s T0 n a b = true → ∀ j ≤ n,
      ∃ c, cstepN Sol.Tc.Gemm.body (iexL s) (decS T0) j a = some c ∧
        cstepN Sol.Tc.Gemm.body (iexC (TLy M s)) (decS T0) j a = some c
  | 0, a, b, _, j, hj => by obtain rfl : j = 0 := by omega
                            exact ⟨a, rfl, rfl⟩
  | n + 1, a, b, h, 0, _ => ⟨a, rfl, rfl⟩
  | n + 1, a, b, h, j + 1, hj => by
    simp only [walkDM, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      obtain ⟨c, hc1, hc2⟩ := walkDM_at h j (by omega)
      exact ⟨c, by simp [cstepN, hst, hc1],
        by simp [cstepN, ctstep_mono (fun pr gi r h => iexL_le M s h) hst, hc2]⟩
    · cases h

theorem rec16_2400 : rec16 2400 = some (ck 12) := reach_ck12 (T := 16) (by omega) (by omega)

/-- Steady stretch `i`: the 16-tile run's step `2400 + j`, with `TripRel i`. -/
theorem place_steady {T T0 m i j : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hi1 : 1 ≤ i) (hi : i ≤ m) (hj : j ≤ 1734) :
    ∃ c c', rec16 (2400 + j) = some c ∧ runT M T T0 m (2400 + 1734 * i + j) = some c' ∧
      CRel (TripRel i) c c' := by
  obtain ⟨b, hb, hr⟩ := steadyC (stwExt m (stwOf T0)) (T := T) (by omega) (by omega) hM i (Nat.zero_le i) (by omega)
  obtain ⟨c, hc1, hc2⟩ := walkOKM_at (M := M) (T := T) (by omega) (by omega) walkM_trips j hj
  obtain ⟨c', hc', hrr⟩ := tripsC_at (m := i) (stwExt m (stwOf T0)) (T := T) (by omega) (by omega) hM
    (by unfold Mmax; omega) (by omega) walkM_trips hr hj hc2
  refine ⟨c, c', ?_, ?_, hrr⟩
  · have e := rec16_2400
    unfold rec16 at e ⊢
    rw [cstepN_add, e]; exact hc1
  · unfold runT; rw [cstepN_add, hb]; exact hc'

/-- The drain: the `T0` drain's step `j`, with `TripRel m`. -/
theorem place_drain {T T0 m j : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 0 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) (hj : j ≤ nOf T0) :
    ∃ c c', recD T0 j = some c ∧ runT M T T0 m (4134 + 1734 * m + j) = some c' ∧ CRel (TripRel m) c c' := by
  have h9 : 9 ≤ T0 := by omega
  obtain ⟨b0, hb0, hr0⟩ := steadyC (stwExt m (stwOf T0)) (T := T) (by omega) (by omega) hM m hm (by omega)
  obtain ⟨b, hb, hr⟩ := trip_of_walkC (m := m) (stwExt m (stwOf T0)) (T := T) (by omega) (by omega) hM
    (by unfold Mmax; omega) (by omega) walkM_trips hr0
  obtain ⟨c, hc1, hc2⟩ := walkDM_at (M := M) (drainW_of hT0) j hj
  obtain ⟨c', hc', hrr⟩ := drain_at (m := m) (M := M) h9 (by omega) hM (by unfold Mmax; omega)
    (drainW_of hT0) hr hj hc2
  subst hT
  refine ⟨c, c', hc1, ?_, hrr⟩
  unfold runT
  rw [show 4134 + 1734 * m + j = ((2400 + 1734 * m) + 1734) + j by ring, cstepN_add, cstepN_add, hb0]
  simp only [Option.bind_some, hb, hc']

end Sol.TcAnyM
