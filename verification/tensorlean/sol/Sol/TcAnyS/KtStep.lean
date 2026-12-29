import Sol.TcAnyS.TripBase

/-! # Computed checks: an add or compare whose operands' images three trips on are known

For the K-term registers the relation names the image of each register's term three trips on.
`imgOp a o` computes what the related state holds in operand `o` from `a` alone; an add or compare
then passes `binOK` where its result on `a` and its result on those images are related as the
relation says, checked as a Boolean. A guard passes `ktGuardOK` where the decision on `a`'s guard
and on its image agree. -/

namespace Sol.TcAnyS
open Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StepVal Sol.Tc.SymTc Sol.TcKS.GemmRunG

/-- The image three trips on of register `k`'s term `v`, as the relation fixes it. -/
def imgKey (k : RegKey) (v : SymTerm) : Option SymTerm :=
  match deltaOf k with
  | some δ => match v with
    | .const z => some (.const (z + δ))
    | _ => none
  | none =>
    if addrKey k then
      match v with
      | .app2 (.ibin .add t) X (.const c) => some (.app2 (.ibin .add t) (rn (ρL 768) X) (.const (c + 384)))
      | _ => none
    else if ktKey k then ktMap k v
    else if IsAcc v then none else some (rn (ρL 768) v)

theorem imgKey_sound {k : RegKey} {x y w : SymTerm} (h : KeyRel k x y) (hw : imgKey k x = some w) : y = w := by
  unfold imgKey at hw
  split at hw
  · rename_i δ hδ
    obtain ⟨z, rfl, rfl⟩ := (keyRel_const hδ).mp h
    simp only [Option.some.injEq] at hw
    exact hw
  · rename_i hδ
    obtain ⟨n1, n2, n3⟩ := deltaOf_none hδ
    unfold KeyRel at h
    simp only [n1, n2, n3, if_false] at h
    by_cases ha : addrKey k = true
    · simp only [ha, if_true] at h hw
      obtain ⟨t, X, c, rfl, rfl, -, -⟩ := h
      simp only [Option.some.injEq] at hw
      exact hw
    · simp only [ha, if_false, Bool.false_eq_true] at h hw
      by_cases hk : ktKey k = true
      · simp only [hk, if_true] at h hw
        rw [h.1] at hw
        exact Option.some.inj hw
      · simp only [hk, if_false, Bool.false_eq_true] at h hw
        by_cases hacc : IsAcc x = true
        · simp only [hacc, if_true] at hw; cases hw
        · simp only [hacc, if_false, Bool.false_eq_true] at h hw
          rw [h]; exact Option.some.inj hw

/-- The image three trips on of an operand. -/
def imgOp (a : PureRegs) : {τ : Ty} → Operand τ → Option SymTerm
  | τ, .reg x => imgKey (tyCode τ, x.idx) (a.get τ x.idx)
  | .pred, .imm b => some (.const (if b then 1 else 0))
  | .bits w, .imm z => some (.const (z % 2 ^ w.bits))
  | .pred, .shared _ => none
  | .bits _, .shared _ => none

theorem imgOp_sound {a b : PureRegs} (h : TripRel a b) {τ : Ty} {o : Operand τ} {w : SymTerm}
    (hw : imgOp a o = some w) : b.opnd o = w := by
  match τ, o with
  | τ, .reg x => exact imgKey_sound (h.2.2 τ x.idx) hw
  | .pred, .imm _ => simp only [imgOp, Option.some.injEq] at hw; rw [← hw]; rfl
  | .bits _, .imm _ => simp only [imgOp, Option.some.injEq] at hw; rw [← hw]; rfl
  | .pred, .shared _ => cases hw
  | .bits _, .shared _ => cases hw

/-- The integer-variable map of the run's parameters. -/
abbrev defVS : Var → Bool := paramSpecIntVar Sol.TcKS.GemmRun.ps

/-- An add or compare whose result on the related side is fixed by its operands' images. -/
def binOK (a : PureRegs) (gi : GInstr) : Bool :=
  gi.guard.isNone && match gi.instr with
  | .setp cmp t d p q => match imgOp a p, imgOp a q with
    | some wp, some wq => krelB (tyCode .pred, d.idx) (pureMk2 (.setp cmp t) (a.opnd p) (a.opnd q))
        (pureMk2 (.setp cmp t) wp wq)
    | _, _ => false
  | .ibin op t d p q => match imgOp a p, imgOp a q with
    | some wp, some wq =>
      isTotalInt defVS (a.opnd p) && isTotalInt defVS (a.opnd q) &&
        isIntOnly defVS (pureMk2 (.ibin op t) (a.opnd p) (a.opnd q)) &&
        isTotalInt defVS wp && isTotalInt defVS wq && isIntOnly defVS (pureMk2 (.ibin op t) wp wq) &&
        krelB (tyCode (.bits t.width), d.idx) (pureMk2 (.ibin op t) (a.opnd p) (a.opnd q))
          (pureMk2 (.ibin op t) wp wq)
    | _, _ => false
  | _ => false

theorem binOK_sound {a : PureRegs} {gi : GInstr} (hok : binOK a gi = true) {b : PureRegs} (h : TripRel a b)
    {r : PureExecResult} (ha : iex a gi = some r) :
    ∃ r', iex b gi = some r' ∧ TripRel r.regs r'.regs ∧ r.mayExit = r'.mayExit := by
  simp only [binOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨hg, hok⟩ := hok
  split at hok
  · rename_i cmp t d p q hi
    split at hok
    · rename_i wp wq hp hq
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      refine ⟨_, [], ?_, tripRel_setRel h (krelB_sound hok)⟩
      simp only [pureStepInstr, imgOp_sound h hp, imgOp_sound h hq]
    · cases hok
  · rename_i op t d p q hi
    split at hok
    · rename_i wp wq hp hq
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
      have hk : LocKind gi.instr := by rw [hi]; trivial
      apply iex_sim_ordinary hg hk _ ha
      intro a' rs has
      rw [hi] at has ⊢
      simp only [pureStepInstr, h1, h2, h3, Bool.and_self, if_true, Option.some.injEq, Prod.mk.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      refine ⟨_, [], ?_, tripRel_setRel h (krelB_sound h7)⟩
      simp only [pureStepInstr, imgOp_sound h hp, imgOp_sound h hq, h4, h5, h6, Bool.and_self, if_true]
    · cases hok
  · cases hok

/-- A guard whose decision on the image three trips on is the same. -/
def ktGuardOK (a : PureRegs) (g : Guard) : Bool :=
  match imgKey (tyCode .pred, g.pred.idx) (a.get .pred g.pred.idx) with
  | some w => (decK 16 (a.guard g)).isSome &&
      decK 16 (a.guard g) == decK 16 (if g.neg then pureMk1 .pnot w else w)
  | none => false

theorem ktGuardOK_sound {a b : PureRegs} {g : Guard} (hok : ktGuardOK a g = true) (h : TripRel a b) :
    decK 16 (a.guard g) = decK 16 (b.guard g) := by
  unfold ktGuardOK at hok
  split at hok
  · rename_i w hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hb : b.get .pred g.pred.idx = w := imgKey_sound (h.2.2 .pred g.pred.idx) hw
    rw [hok.2]
    simp only [PureRegs.guard, hb]
  · cases hok

end Sol.TcAnyS
