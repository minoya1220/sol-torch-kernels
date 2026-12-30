import Sol.TcAnyM.TripRel
import Sol.TcAny.Local
import Sol.TcAnyM.Local2

/-! # A plain instruction keeps the three-trip relation

An instruction of the loop's kinds that reads only plain registers holding no accumulator, and writes
only plain registers, keeps the relation: on the trip three on it reads the renamed operands, so by
locality and the renaming lemma it writes the renamed values. -/

namespace Sol.TcAnyM
open Sol.TcAny Sol.TcAnyS
variable {m : Nat}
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

theorem plain_stepInstr {a b : PureRegs} (h : TripRel m a b) (hbase : rn (ρL (768 * m)) a.base = a.base)
    {block : Dim3} {ps : List ParamSpec} {D : Bool} {i : Instr} (hk : LocKind i)
    (hsrc : ∀ p ∈ i.srcs, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    (hdst : ∀ p ∈ i.dsts, PlainKeyM (tyCode p.1, p.2))
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a i D = some (a', rs)) :
    ∃ b' rs', pureStepInstr block ps b i D = some (b', rs') ∧ TripRel m a' b' ∧ rs'.isEmpty = rs.isEmpty := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  obtain ⟨hb, hks, hr⟩ := h
  have hR := pureStepInstr_rn hL block ps a i D
  rw [ha] at hR
  simp only [Option.map_some] at hR
  have hag : AgreeOn i.srcs (rnR (ρL (768 * m)) a) b := by
    intro p hp
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h6, h7⟩, hacc⟩ := hsrc p hp
    have := hr p.1 p.2
    unfold KeyRel at this
    simp only [h1, h2, h3, h4, h6, h7, hacc, if_false, Bool.false_eq_true] at this
    rw [get_rn hL.initReg, this]
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase, hb]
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
    · rw [← get_setAll_in (rnR (ρL (768 * m)) a) b W τ j hin, ← hW1, get_rn hL.initReg]
      obtain ⟨w, hw, hwk⟩ := List.mem_map.mp hin
      have hp := hdst _ (hW3 w hw)
      rw [hwk] at hp
      exact keyRel_plain hp _
    · rw [get_setAll_out b W τ j hin]
      have e : (rnR (ρL (768 * m)) a').get τ j = (setAll (rnR (ρL (768 * m)) a) W).get τ j := by rw [hW1]
      rw [get_setAll_out _ W τ j hin, get_rn hL.initReg, get_rn hL.initReg] at e
      rw [rn_inj hL.inj e]
      exact hr τ j

theorem plain_stepInstr2 {a b : PureRegs} (h : TripRel m a b) (hbase : rn (ρL (768 * m)) a.base = a.base)
    {block : Dim3} {ps : List ParamSpec} {D : Bool} {i : Instr} (hk : LocKind2 i)
    (hsrc : ∀ p ∈ i.srcs, PlainKeyM (tyCode p.1, p.2) ∧ IsAcc (a.get p.1 p.2) = false)
    (hdst : ∀ p ∈ i.dsts, PlainKeyM (tyCode p.1, p.2))
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a i D = some (a', rs)) :
    ∃ b' rs', pureStepInstr block ps b i D = some (b', rs') ∧ TripRel m a' b' ∧ rs'.isEmpty = rs.isEmpty := by
  have hL := ρL_loopRn (d := 768 * m) (by omega)
  obtain ⟨hb, hks, hr⟩ := h
  have hR := pureStepInstr_rn hL block ps a i D
  rw [ha] at hR
  simp only [Option.map_some] at hR
  have hag : AgreeOn i.srcs (rnR (ρL (768 * m)) a) b := by
    intro p hp
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h6, h7⟩, hacc⟩ := hsrc p hp
    have := hr p.1 p.2
    unfold KeyRel at this
    simp only [h1, h2, h3, h4, h6, h7, hacc, if_false, Bool.false_eq_true] at this
    rw [get_rn hL.initReg, this]
  have hbs : (rnR (ρL (768 * m)) a).base = b.base := by simp only [rnR]; rw [hbase, hb]
  obtain ⟨W, hW1, hW2, hW3⟩ := pureStepInstr_local2 hk hbs hag hR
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
    · rw [← get_setAll_in (rnR (ρL (768 * m)) a) b W τ j hin, ← hW1, get_rn hL.initReg]
      obtain ⟨w, hw, hwk⟩ := List.mem_map.mp hin
      have hp := hdst _ (hW3 w hw)
      rw [hwk] at hp
      exact keyRel_plain hp _
    · rw [get_setAll_out b W τ j hin]
      have e : (rnR (ρL (768 * m)) a').get τ j = (setAll (rnR (ρL (768 * m)) a) W).get τ j := by rw [hW1]
      rw [get_setAll_out _ W τ j hin, get_rn hL.initReg, get_rn hL.initReg] at e
      rw [rn_inj hL.inj e]
      exact hr τ j

theorem mk2_fbin_app {op : FBin} {mods : FMods} {t : FTy} {x y : SymTerm} (hc : IsAcc x = true ∨ IsAcc y = true)
    (hx : x ≠ .unknown) (hy : y ≠ .unknown) : mk2 (.fbin op mods t) x y = .app2 (.fbin op mods t) x y := by
  unfold mk2
  split
  · rcases hc with h | h <;> simp [IsAcc] at h
  all_goals first | (simp_all) | rfl

theorem tripRel_setAcc {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} (hk : PlainKeyM (tyCode τ, i))
    {va vb : SymTerm} (ha : IsAcc va = true) (hb : IsAcc vb = true) : TripRel m (a.set τ i va) (b.set τ i vb) := by
  obtain ⟨hb0, hks, hr⟩ := h
  refine ⟨hb0, keys_assocSet _ _ hks _ _ _, ?_⟩
  intro τ' j
  rw [get_set, get_set]
  split
  · rename_i he
    rw [beq_iff_eq.mp he]
    obtain ⟨⟨h1, h2, h3, h4⟩, h6, h7⟩ := hk
    unfold KeyRel
    simp only [h1, h2, h3, h4, h6, h7, ha, hb, if_false, if_true, Bool.false_eq_true]
  · exact hr τ' j

/-- A plain register of `a` and its partner in `b`: renamed, or both accumulators. -/
theorem plain_get {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} (hk : PlainKeyM (tyCode τ, i)) :
    (IsAcc (a.get τ i) = true ∧ IsAcc (b.get τ i) = true) ∨
      (IsAcc (a.get τ i) = false ∧ b.get τ i = rn (ρL (768 * m)) (a.get τ i)) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h6, h7⟩ := hk
  have := h.2.2 τ i
  unfold KeyRel at this
  simp only [h1, h2, h3, h4, h6, h7, if_false, Bool.false_eq_true] at this
  cases hacc : IsAcc (a.get τ i)
  · simp only [hacc, Bool.false_eq_true, if_false] at this; exact Or.inr ⟨rfl, this⟩
  · simp only [hacc, if_true] at this; exact Or.inl ⟨rfl, this⟩

theorem ne_unknown_partner {a b : PureRegs} (h : TripRel m a b) {τ : Ty} {i : Nat} (hk : PlainKeyM (tyCode τ, i))
    (hu : a.get τ i ≠ .unknown) : b.get τ i ≠ .unknown := by
  rcases plain_get h hk with ⟨-, hb⟩ | ⟨-, hb⟩
  · intro e; rw [e] at hb; simp [IsAcc] at hb
  · rw [hb]; intro e; exact hu (rn_eq_unknown.mp e)

/-- An accumulate step: `fbin` of two registers, one an accumulator, neither unknown. -/
theorem acc_stepInstr {a b : PureRegs} (h : TripRel m a b) {block : Dim3} {ps : List ParamSpec} {D : Bool}
    {op : FBin} {mods : FMods} {t : FTy} {d rx ry : Reg (.bits t.width)}
    (hkd : PlainKeyM (tyCode (.bits t.width), d.idx)) (hkx : PlainKeyM (tyCode (.bits t.width), rx.idx))
    (hky : PlainKeyM (tyCode (.bits t.width), ry.idx))
    (hux : a.get (.bits t.width) rx.idx ≠ .unknown) (huy : a.get (.bits t.width) ry.idx ≠ .unknown)
    (hacc : IsAcc (a.get (.bits t.width) rx.idx) = true ∨ IsAcc (a.get (.bits t.width) ry.idx) = true)
    {a' : PureRegs} {rs : List Reconstruct.StmtCert.SymGlobalRead}
    (ha : pureStepInstr block ps a (.fbin op mods t d (.reg rx) (.reg ry)) D = some (a', rs)) :
    ∃ b', pureStepInstr block ps b (.fbin op mods t d (.reg rx) (.reg ry)) D = some (b', rs) ∧ TripRel m a' b' := by
  simp only [pureStepInstr, PureRegs.opnd, pureMk2_eq, Option.some.injEq, Prod.mk.injEq] at ha ⊢
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨_, ⟨rfl, rfl⟩, tripRel_setAcc h hkd ?_ ?_⟩
  · rw [mk2_fbin_app hacc hux huy]; rfl
  · have hacc' : IsAcc (b.get (.bits t.width) rx.idx) = true ∨ IsAcc (b.get (.bits t.width) ry.idx) = true := by
      rcases hacc with hx | hx
      · left
        rcases plain_get h hkx with ⟨-, hb⟩ | ⟨ha', -⟩
        · exact hb
        · rw [hx] at ha'; cases ha'
      · right
        rcases plain_get h hky with ⟨-, hb⟩ | ⟨ha', -⟩
        · exact hb
        · rw [hx] at ha'; cases ha'
    rw [mk2_fbin_app hacc' (ne_unknown_partner h hkx hux) (ne_unknown_partner h hky huy)]; rfl

end Sol.TcAnyM
