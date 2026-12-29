import Sol.TcAny.TripRel
import Sol.TcAny.Local

/-! # A plain instruction keeps the three-trip relation

An instruction of the loop's kinds that reads only plain registers holding no accumulator, and writes
only plain registers, keeps the relation: on the trip three on it reads the renamed operands, so by
locality and the renaming lemma it writes the renamed values. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- The keys a write list writes. -/
def wkeys (W : List (Ty × Nat × SymTerm)) : List RegKey := W.map fun w => (tyCode w.1, w.2.1)

theorem keys_setAll {x y : PureRegs} (h : x.entries.map (·.1) = y.entries.map (·.1)) (W : List (Ty × Nat × SymTerm)) :
    (setAll x W).entries.map (·.1) = (setAll y W).entries.map (·.1) := by
  induction W generalizing x y with
  | nil => exact h
  | cons w W ih =>
    simp only [setAll, List.foldl_cons] at ih ⊢
    exact ih (keys_assocSet _ _ h _ _ _)

theorem get_setAll_out (x : PureRegs) (W : List (Ty × Nat × SymTerm)) (τ : Ty) (j : Nat)
    (h : (tyCode τ, j) ∉ wkeys W) : (setAll x W).get τ j = x.get τ j := by
  induction W generalizing x with
  | nil => rfl
  | cons w W ih =>
    simp only [wkeys, List.map_cons, List.mem_cons, not_or] at h
    simp only [setAll, List.foldl_cons] at ih ⊢
    rw [ih _ h.2, get_set]
    have : ((tyCode τ, j) == (tyCode w.1, w.2.1)) = false := by simpa using h.1
    simp [this]

theorem get_setAll_in (x y : PureRegs) (W : List (Ty × Nat × SymTerm)) (τ : Ty) (j : Nat)
    (h : (tyCode τ, j) ∈ wkeys W) : (setAll x W).get τ j = (setAll y W).get τ j := by
  induction W generalizing x y with
  | nil => simp [wkeys] at h
  | cons w W ih =>
    simp only [setAll, List.foldl_cons] at ih ⊢
    by_cases hin : (tyCode τ, j) ∈ wkeys W
    · exact ih _ _ hin
    · have e1 := get_setAll_out (x.set w.1 w.2.1 w.2.2) W τ j hin
      have e2 := get_setAll_out (y.set w.1 w.2.1 w.2.2) W τ j hin
      simp only [setAll] at e1 e2
      rw [e1, e2, get_set, get_set]
      simp only [wkeys, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · exact absurd h hin

theorem setAll_base (x : PureRegs) (W : List (Ty × Nat × SymTerm)) : (setAll x W).base = x.base := by
  induction W generalizing x with
  | nil => rfl
  | cons w W ih => simp only [setAll, List.foldl_cons] at ih ⊢; rw [ih]; rfl

theorem keys_rnR (ρ : Var → Var) (x : PureRegs) : (rnR ρ x).entries.map (·.1) = x.entries.map (·.1) := by
  simp [rnR, List.map_map, Function.comp_def]

theorem plain_stepInstr {a b : PureRegs} (h : TripRel a b) (hbase : rn (ρL 768) a.base = a.base)
    {block : Dim3} {ps : List ParamSpec} {D : Bool} {i : Instr} (hk : LocKind i)
    (hsrc : ∀ p ∈ i.srcs, PlainKey (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    (hdst : ∀ p ∈ i.dsts, PlainKey (tyCode p.1, p.2))
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a i D = some (a', rs)) :
    ∃ b' rs', pureStepInstr block ps b i D = some (b', rs') ∧ TripRel a' b' ∧ rs'.isEmpty = rs.isEmpty := by
  have hL := ρL_loopRn (d := 768) (by norm_num)
  obtain ⟨hb, hks, hr⟩ := h
  have hR := pureStepInstr_rn hL block ps a i D
  rw [ha] at hR
  simp only [Option.map_some] at hR
  have hag : AgreeOn i.srcs (rnR (ρL 768) a) b := by
    intro p hp
    obtain ⟨⟨h1, h2, h3, h4⟩, hacc⟩ := hsrc p hp
    have := hr p.1 p.2
    unfold KeyRel at this
    simp only [h1, h2, h3, h4, hacc, if_false, Bool.false_eq_true] at this
    rw [get_rn hL.initReg, this]
  have hbs : (rnR (ρL 768) a).base = b.base := by simp only [rnR]; rw [hbase, hb]
  obtain ⟨W, hW1, hW2, hW3⟩ := pureStepInstr_local hk hbs hag hR
  refine ⟨_, _, hW2, ⟨?_, ?_, ?_⟩, by simp⟩
  · have e := congrArg PureRegs.base hW1
    rw [setAll_base] at e
    simp only [rnR, hbase] at e
    rw [setAll_base, ← hb]
    exact rn_inj hL.inj (e.trans hbase.symm)
  · have e := congrArg (fun x : PureRegs => x.entries.map (·.1)) hW1
    simp only [keys_rnR] at e
    rw [e]
    exact keys_setAll (by rw [keys_rnR, hks]) W
  · intro τ j
    by_cases hin : (tyCode τ, j) ∈ wkeys W
    · rw [← get_setAll_in (rnR (ρL 768) a) b W τ j hin, ← hW1, get_rn hL.initReg]
      obtain ⟨w, hw, hwk⟩ := List.mem_map.mp hin
      have hp := hdst _ (hW3 w hw)
      rw [hwk] at hp
      exact keyRel_plain hp _
    · rw [get_setAll_out b W τ j hin]
      have e : (rnR (ρL 768) a').get τ j = (setAll (rnR (ρL 768) a) W).get τ j := by rw [hW1]
      rw [get_setAll_out _ W τ j hin, get_rn hL.initReg, get_rn hL.initReg] at e
      rw [rn_inj hL.inj e]
      exact hr τ j

end Sol.TcAny
