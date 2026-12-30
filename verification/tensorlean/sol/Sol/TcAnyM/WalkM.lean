import Sol.TcAnyM.KtStepM
import Sol.TcAnyM.AccStepM
import Sol.TcAnyS.PrefixT

/-! # Checking three trips position by position, for every multiple of three trips

`walkOKM n a b`: `n` steps (for 16 tiles) take `a` to `b`, and at each state on the way the next
instruction passes one of the checks and the next guard is either a plain guard decided without the
tile count or one of the K guards numbered 3 to 5. Its soundness: for every tile count `T` from 9 to
1003 the run for `T` tiles, with tables for any number of trips, passes the same states; and every
state related to `a` by `TripRel m`, for `3 m + 8 ≤ T` and `m ≤ Mmax`, runs `n` steps to a state
related to `b`. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {m M : Nat}

/-- Any of the instruction checks. -/
def instrOKM (a : PureRegs) (gi : GInstr) : Bool :=
  posOKM a gi || accStepOK a gi || accStepROK a gi || ktIncOK a gi || kt45OK a gi || kt43OK a gi

theorem instrOKM_sound {a : PureRegs} {gi : GInstr} (hok : instrOKM a gi = true) (hM : Mroom M) (hm : m ≤ Mmax)
    {b : PureRegs} (h : TripRel m a b) {r : PureExecResult} (ha : iexX M a gi = some r) :
    ∃ r', iexX M b gi = some r' ∧ TripRel m r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [instrOKM, Bool.or_eq_true] at hok
  rcases hok with ((((hk | hk) | hk) | hk) | hk) | hk
  · exact posOKM_sound hk hM hm h ha
  · exact accStepOK_sound hk h ha
  · exact accStepROK_sound hk h ha
  · exact ktIncOK_sound hk h ha
  · exact kt45OK_sound hk h ha
  · exact kt43OK_sound hk hm h ha

/-- A plain guard decided without the tile count, or a K guard numbered 3 to 5. -/
def guardOKM (a : PureRegs) (g : Guard) : Bool :=
  (guardOK a g && (decAllG (a.guard g)).isSome) || ktGuardOKM a g

theorem guardOK_soundM {T : Nat} {a b : PureRegs} {g : Guard} (hok : guardOK a g = true) (h : TripRel m a b) :
    decS T (a.guard g) = decS T (b.guard g) := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  simp only [guardOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
  have hg : b.get .pred g.pred.idx = rn (ρL (768 * m)) (a.get .pred g.pred.idx) :=
    get_rn_of_plain h ⟨plainKey_of hok.1, by simp [accKeyB, show tyCode Ty.pred = 0 from rfl],
      by simp [packKeyB, show tyCode Ty.pred = 0 from rfl]⟩ hok.2
  have : b.guard g = rn (ρL (768 * m)) (a.guard g) := by
    simp only [PureRegs.guard, hg, pureMk1_eq]
    split_ifs <;> simp [rn_mk1 hL.inj]
  rw [this, decS_rn]

theorem guardOKM_sound {T : Nat} {a b : PureRegs} {g : Guard} (hok : guardOKM a g = true) (h : TripRel m a b)
    (hT : 3 * m + 8 ≤ T) (h4 : T ≤ 1003) : decS T (a.guard g) = decS T (b.guard g) := by
  simp only [guardOKM, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨hk, -⟩ | hk
  · exact guardOK_soundM hk h
  · exact ktGuardOKM_sound hk h hT h4

/-- The guard decides for `T` tiles as for 16. -/
theorem guardOKM_T {T : Nat} {a : PureRegs} {g : Guard} (hok : guardOKM a g = true) (h9 : 9 ≤ T) (h4 : T ≤ 1003) :
    decS T (a.guard g) = decS 16 (a.guard g) := by
  simp only [guardOKM, Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨-, hs⟩ | hk
  · exact decS_eq_of (Or.inl hs)
  · simp only [ktGuardOKM, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨⟨hneg, -⟩, hk⟩ := hk
    split at hk
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      have ha : a.guard g = kTerm e := by
        simp only [PureRegs.guard, hneg, Bool.false_eq_true, if_false]; exact kGuard_sound he
      rw [ha]
      exact decS_eq_of (Or.inr (kAgree_le h9 h4 e (by omega)))
    · cases hk

/-- The check at one state. -/
def stepOKAtM (c : CSt) : Bool :=
  !c.exited && match c.fr with
  | f :: _ => match f.dec Sol.Tc.Gemm.body with
    | some (.instr gi) => instrOKM c.regs gi
    | some (.ite g _ _) => guardOKM c.regs g
    | _ => true
  | [] => true

/-- `n` checked steps from `a` reach `b`. -/
def walkOKM : Nat → CSt → CSt → Bool
  | 0, a, b => cstEq a b
  | n + 1, a, b => stepOKAtM a && match ctstep Sol.Tc.Gemm.body iex (decS 16) a with
    | some (a', _) => walkOKM n a' b
    | none => false

theorem walkOKM_append {n k : Nat} {a b c : CSt} (h1 : walkOKM n a b = true) (h2 : walkOKM k b c = true) :
    walkOKM (n + k) a c = true := by
  induction n generalizing a with
  | zero => simp only [walkOKM] at h1; rw [cstEq_eq h1, Nat.zero_add]; exact h2
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [walkOKM, Bool.and_eq_true] at h1 ⊢
    obtain ⟨h0, h1⟩ := h1
    refine ⟨h0, ?_⟩
    split at h1
    · exact ih h1
    · cases h1

/-- One checked step for `T` tiles, tables for any number of trips: as for 16. -/
theorem ctstep_T {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) {a : CSt} (hok : stepOKAtM a = true)
    {x : CSt × PureExecResult} (hs : ctstep Sol.Tc.Gemm.body iex (decS 16) a = some x) :
    ctstep Sol.Tc.Gemm.body (iexX M) (decS T) a = some x := by
  apply ctstep_mono (fun pr gi r h => iex_le_iexX M h)
  rw [ctstep_dec_congr (d₂ := decS 16)]
  · exact hs
  · intro g hg
    unfold headGuard at hg
    simp only [stepOKAtM, Bool.and_eq_true] at hok
    split at hg
    · rename_i f k hfr
      rw [hfr] at hok
      split at hg
      · rename_i g' s₁ s₂ he
        simp only [he, Option.some.injEq] at hg hok
        subst hg
        exact guardOKM_T hok.2 h9 h4
      · cases hg
    · cases hg

theorem walkOKM_sound {T : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) : ∀ {n : Nat} {a b : CSt}, walkOKM n a b = true →
    cstepN Sol.Tc.Gemm.body (iexX M) (decS T) n a = some b ∧
      ∀ k < n, ∀ c, cstepN Sol.Tc.Gemm.body (iexX M) (decS T) k a = some c → stepOKAtM c = true
  | 0, a, b, h => by
    simp only [walkOKM] at h
    exact ⟨by rw [cstEq_eq h]; rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, a, b, h => by
    simp only [walkOKM, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    split at h
    · rename_i a' r hst
      have hst' := ctstep_T (M := M) h9 h4 h0 hst
      obtain ⟨hN, hW⟩ := walkOKM_sound h9 h4 h
      refine ⟨by simp [cstepN, hst', hN], ?_⟩
      intro k hk c hc
      cases k with
      | zero => simp only [cstepN, Option.some.injEq] at hc; subst hc; exact h0
      | succ k =>
        simp only [cstepN, hst'] at hc
        exact hW k (by omega) c hc
    · cases h

/-- The window: states that pass the check. -/
def WokM (c : CSt) : Prop := stepOKAtM c = true

theorem iexSimW_okM (hM : Mroom M) (hm : m ≤ Mmax) : IexSimW (TripRel m) (iexX M) Sol.Tc.Gemm.body WokM := by
  intro f k a b gi r hW hf hR ha
  simp only [WokM, stepOKAtM, Bool.not_false, Bool.true_and, hf] at hW
  exact instrOKM_sound hW hM hm hR ha

theorem decSimW_okM {T : Nat} (hT : 3 * m + 8 ≤ T) (h4 : T ≤ 1003) :
    DecSimW (TripRel m) (decS T) Sol.Tc.Gemm.body WokM := by
  intro f k a b g s₁ s₂ hW hf hR
  simp only [WokM, stepOKAtM, Bool.not_false, Bool.true_and, hf] at hW
  exact guardOKM_sound hW hR hT h4

/-- The trip lemma from a checked run, for `T` tiles and every allowed multiple. -/
theorem trip_of_walkM {T n : Nat} (h9 : 9 ≤ T) (h4 : T ≤ 1003) (hM : Mroom M) (hm : m ≤ Mmax)
    (hT : 3 * m + 8 ≤ T) {a a' b : CSt} (hw : walkOKM n a a' = true) (h : CRel (TripRel m) a b) :
    cstepN Sol.Tc.Gemm.body (iexX M) (decS T) n a = some a' ∧
    ∃ b', cstepN Sol.Tc.Gemm.body (iexX M) (decS T) n b = some b' ∧ CRel (TripRel m) a' b' := by
  obtain ⟨hN, hW⟩ := walkOKM_sound (M := M) h9 h4 hw
  exact ⟨hN, cstepN_simW (iexSimW_okM hM hm) (decSimW_okM hT h4) n hW h hN⟩

end Sol.TcAnyM
