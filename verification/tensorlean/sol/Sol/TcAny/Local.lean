import Sol.TcAny.RenameStep

/-! # Locality of the instruction stepper

For the kinds of ordinary instruction the GEMM loop runs, the stepper's result depends on the
register file only through the registers the instruction reads: on two register files that agree
there (and on the shared base), it makes the same writes. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.SymTerm PtxSem.Symbolic.Reconstruct.PureCert

/-- Two register files agree on the listed registers. -/
def AgreeOn (S : List (Ty × Nat)) (a b : PureRegs) : Prop := ∀ p ∈ S, a.get p.1 p.2 = b.get p.1 p.2

theorem AgreeOn.mono {S T : List (Ty × Nat)} {a b : PureRegs} (h : AgreeOn T a b) (hs : S ⊆ T) : AgreeOn S a b :=
  fun p hp => h p (hs hp)

theorem opnd_agree {a b : PureRegs} (hb : a.base = b.base) {τ : Ty} (o : Operand τ)
    (h : AgreeOn o.regs a b) : a.opnd o = b.opnd o := by
  cases o with
  | reg x => exact h (τ, x.idx) (by simp [Operand.regs])
  | imm z => cases τ <;> rfl
  | shared off => cases τ <;> simp [PureRegs.opnd, PureRegs.sharedAddr, hb]

/-- Writes in order. -/
def setAll (pr : PureRegs) (W : List (Ty × Nat × SymTerm)) : PureRegs :=
  W.foldl (fun r w => r.set w.1 w.2.1 w.2.2) pr

/-- The kinds the loop runs that go through the stepper. -/
def LocKind : Instr → Prop
  | .ibin .. | .shl .. | .shr .. | .mulWide .. | .setp .. | .selp .. | .mov .. | .movSReg .. | .fbin ..
  | .pack .. | .unpack .. => True
  | _ => False

theorem pureStepInstr_local {block : Dim3} {ps : List ParamSpec} {D : Bool} {i : Instr} (hk : LocKind i)
    {a b : PureRegs} (hb : a.base = b.base) (h : AgreeOn i.srcs a b) {a' : PureRegs} {rs : List _}
    (ha : pureStepInstr block ps a i D = some (a', rs)) :
    ∃ W, a' = setAll a W ∧ pureStepInstr block ps b i D = some (setAll b W, rs) ∧
      ∀ w ∈ W, (w.1, w.2.1) ∈ i.dsts := by
  cases i <;> simp only [LocKind] at hk
  all_goals simp only [Instr.srcs] at h
  all_goals try contradiction
  case ibin op t d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case shl t d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case shr t d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case mulWide t d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case setp c t d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case fbin op m t d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case pack q d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case selp t d x y c =>
    have hx := opnd_agree hb x (h.mono (by intro p hp; simp [hp]))
    have hy := opnd_agree hb y (h.mono (by intro p hp; simp [hp]))
    have hc := opnd_agree hb c (h.mono (by intro p hp; simp [hp]))
    simp only [pureStepInstr, hx, hy, hc] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case mov τ d x =>
    have hx := opnd_agree hb x h
    simp only [pureStepInstr, hx] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case movSReg d x =>
    simp only [pureStepInstr] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case unpack q lo hi x =>
    have hx := opnd_agree hb x h
    simp only [pureStepInstr, hx] at ha ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    cases lo <;> cases hi
    · exact ⟨[], rfl, rfl, by simp⟩
    · exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩
    · exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩
    · exact ⟨[(_, _, _), (_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩

end Sol.TcAny
