import Sol.TcAnyM.PlacesT

/-! # The T-tile run as a thread trace

`gemmST` is the T-tile run decoded to `TSt`, the trace shape the K = 512 thread simulation
(`TraceSim`) works on. Every place where the trace holds a live instruction lies below `endT T`, and
the formula `kdF` says which notable kind it runs. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS Sol.TcAnyS.K
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.TcKS.GemmRunG

variable {M : Nat}

/-- The T-tile run, decoded. -/
def gemmST (M T T0 m : Nat) : Nat → Option TSt :=
  codedS Sol.Tc.Gemm.body (iexC (TLy M (stwExt m (stwOf T0)))) (decS T) cs0

theorem gemmST_eq (T T0 m k : Nat) : gemmST M T T0 m k = (runT M T T0 m k).bind (cdecode Sol.Tc.Gemm.body) := rfl

theorem recD_end {T0 : Nat} (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : recD T0 (nOf T0) = some (endOf T0) := by
  obtain ⟨c, hc1, hc2⟩ := walkDM_at (M := 0) (drainW_of hT0) (nOf T0) le_rfl
  have := (walkDM_sound (M := 0) (drainW_of hT0)).1
  rw [cstepN_det hc2 this] at hc1
  exact hc1

/-- At the end of the run the state has exited. -/
theorem runT_end {T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) : ∃ e, runT M T T0 m (endT T) = some e ∧ e.exited = true := by
  obtain ⟨c, c', hc1, hc2, hr⟩ := place_drain (M := M) hM hT0 hm hT h4 (j := nOf T0) le_rfl
  rw [recD_end hT0] at hc1
  cases hc1
  have he : 4134 + 1734 * m + nOf T0 = endT T := by
    rw [nOf_eq hT0]; unfold endT barLast bOff; rcases hT0 with rfl | rfl | rfl <;> omega
  rw [he] at hc2
  exact ⟨c', hc2, hr.2.1 ▸ endOf_exited hT0⟩

theorem cstepN_exited {B : Stmt} {e : PureRegs → GInstr → Option PureExecResult} {d : SymTerm → Option Bool}
    {a : CSt} (h : a.exited = true) (n : Nat) : cstepN B e d (n + 1) a = none := by
  simp only [cstepN, ctstep, h, ite_true]

/-- Live places lie before the end. -/
theorem gemmST_lt {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} (hs : gemmST M T T0 m k = some s) (hx : s.exited = false) :
    k < endT T := by
  obtain ⟨e, he, hex⟩ := runT_end (M := M) hM hT0 hm hT h4
  by_contra hk
  rw [gemmST_eq] at hs
  rcases Nat.lt_or_ge (endT T) k with h | h
  · unfold runT at he hs
    rw [show k = endT T + ((k - endT T - 1) + 1) by omega, cstepN_add, he] at hs
    simp [cstepN_exited hex] at hs
  · obtain rfl : k = endT T := by omega
    rw [he] at hs
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff] at hs
    obtain ⟨l, -, rfl⟩ := hs
    simp [hex] at hx

theorem endOf_fr {T0 : Nat} (h : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) : (endOf T0).fr = [] := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- At the end of the run the state has exited with nothing left to run. -/
theorem runT_end' {T T0 m : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) :
    ∃ e, runT M T T0 m (endT T) = some e ∧ e.exited = true ∧ e.fr = [] := by
  obtain ⟨c, c', hc1, hc2, hr⟩ := place_drain (M := M) hM hT0 hm hT h4 (j := nOf T0) le_rfl
  rw [recD_end hT0] at hc1
  cases hc1
  have he : 4134 + 1734 * m + nOf T0 = endT T := by
    rw [nOf_eq hT0]; unfold endT barLast bOff; rcases hT0 with rfl | rfl | rfl <;> omega
  rw [he] at hc2
  exact ⟨c', hc2, hr.2.1 ▸ endOf_exited hT0, hr.1 ▸ endOf_fr hT0⟩

/-- Places with something left to run lie before the end. -/
theorem gemmST_lt' {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} (hs : gemmST M T T0 m k = some s) (hne : s.cont ≠ []) :
    k < endT T := by
  obtain ⟨e, he, hex, hfr⟩ := runT_end' (M := M) hM hT0 hm hT h4
  by_contra hk
  rw [gemmST_eq] at hs
  rcases Nat.lt_or_ge (endT T) k with h | h
  · unfold runT at he hs
    rw [show k = endT T + ((k - endT T - 1) + 1) by omega, cstepN_add, he] at hs
    simp [cstepN_exited hex] at hs
  · obtain rfl : k = endT T := by omega
    rw [he] at hs
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff, hfr] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    simp at hl
    subst hl
    exact hne rfl

/-- A structural step of the trace: no notable event at its place. -/
theorem struct_kdF {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} {st : Stmt} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hc : s.cont = st :: rest) (hst : ∀ gi, st ≠ .instr gi) :
    k < endT T ∧ kdF T k = none := by
  have hk := gemmST_lt' hM hT0 hm hT h4 hs (by rw [hc]; simp)
  refine ⟨hk, ?_⟩
  obtain ⟨c, hc1, hc2⟩ := kdF_at (M := M) hM hT0 hm hT h4 hk
  have hh : notable (headKd c) = false := by
    rw [gemmST_eq, hc1] at hs
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    simp only at hc
    subst hc
    unfold headKd
    obtain ⟨fr, regs, ex⟩ := c
    simp only at hl ⊢
    split
    · rfl
    cases fr with
    | nil => simp at hl
    | cons f fs =>
      simp only [List.mapM_cons] at hl
      cases hf : Frame.dec Sol.Tc.Gemm.body f with
      | none => simp [hf] at hl
      | some a =>
        cases hm : List.mapM (Frame.dec Sol.Tc.Gemm.body) fs with
        | none => simp [hf, hm] at hl
        | some l' =>
          simp only [hf, hm, Option.pure_def, Option.some.injEq, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          simp only [hf]
          split
          · rename_i gi heq; exact absurd (Option.some.inj heq) (hst gi)
          · rfl
  cases h : kdF T k with
  | none => rfl
  | some kd => exact absurd ((hc2 kd).mp h).1 (by rw [hh]; decide)

/-- At a live instruction of the trace, the formula gives its kind when that kind is notable. -/
theorem head_kdF {T T0 m k : Nat} (hM : Mroom M) (hT0 : T0 = 9 ∨ T0 = 10 ∨ T0 = 11) (hm : 1 ≤ m)
    (hT : T = T0 + 3 * m) (h4 : T ≤ 1000) {s : TSt} {gi : GInstr} {rest : List Stmt}
    (hs : gemmST M T T0 m k = some s) (hx : s.exited = false) (hc : s.cont = .instr gi :: rest) :
    k < endT T ∧ ∀ kd, kdF T k = some kd ↔ notable (kdOf gi.instr) = true ∧ kd = kdOf gi.instr := by
  have hk := gemmST_lt hM hT0 hm hT h4 hs hx
  refine ⟨hk, ?_⟩
  obtain ⟨c, hc1, hc2⟩ := kdF_at (M := M) hM hT0 hm hT h4 hk
  have hh : headKd c = kdOf gi.instr := by
    rw [gemmST_eq, hc1] at hs
    simp only [Option.bind_some, cdecode, Option.map_eq_some_iff] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    simp only at hx hc
    subst hc
    unfold headKd
    rw [hx]
    obtain ⟨fr, regs, ex⟩ := c
    simp only at hl ⊢
    cases fr with
    | nil => simp at hl
    | cons f fs =>
      simp only [List.mapM_cons] at hl
      cases hf : Frame.dec Sol.Tc.Gemm.body f with
      | none => simp [hf] at hl
      | some a =>
        cases hm : List.mapM (Frame.dec Sol.Tc.Gemm.body) fs with
        | none => simp [hf, hm] at hl
        | some l' =>
          simp only [hf, hm, Option.bind_some, Option.pure_def, Option.some.injEq, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          simp only [Bool.false_eq_true, ite_false, hf]
  intro kd
  rw [hc2 kd, hh]

end Sol.TcAnyM
