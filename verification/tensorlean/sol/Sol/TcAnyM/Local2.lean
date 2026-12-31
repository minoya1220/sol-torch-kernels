import Sol.TcAny.Local

/-! # More instructions whose step reads only their sources

Conversions, predicate operations and the low multiply-add, used by the epilogue: their step
depends only on their source registers and writes one register. -/

namespace Sol.TcAny
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-- The epilogue's other local instructions. -/
def LocKind2 : Instr → Prop
  | .cvt .. | .pbin .. | .pnot .. | .madLo .. => True
  | _ => False

def locKind2B : Instr → Bool
  | .cvt .. | .pbin .. | .pnot .. | .madLo .. => true
  | _ => false

theorem locKind2_of {i : Instr} (h : locKind2B i = true) : LocKind2 i := by
  cases i <;> simp_all [locKind2B, LocKind2]

theorem pureStepInstr_local2 {block : Dim3} {ps : List ParamSpec} {D : Bool} {i : Instr} (hk : LocKind2 i)
    {a b : PureRegs} (hb : a.base = b.base) (h : AgreeOn i.srcs a b) {a' : PureRegs} {rs : List _}
    (ha : pureStepInstr block ps a i D = some (a', rs)) :
    ∃ W, a' = setAll a W ∧ pureStepInstr block ps b i D = some (setAll b W, rs) ∧
      ∀ w ∈ W, (w.1, w.2.1) ∈ i.dsts := by
  cases i <;> simp only [LocKind2] at hk
  all_goals simp only [Instr.srcs] at h
  all_goals try contradiction
  case cvt irnd md dt st dw sw d x =>
    have hx := opnd_agree hb x h
    simp only [pureStepInstr, hx] at ha ⊢
    cases dt <;> cases st <;> simp only at ha ⊢
    all_goals (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)
  case pbin op d x y =>
    have hx := opnd_agree hb x (h.mono (List.subset_append_left _ _))
    have hy := opnd_agree hb y (h.mono (List.subset_append_right _ _))
    simp only [pureStepInstr, hx, hy] at ha ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩
  case pnot d x =>
    have hx := opnd_agree hb x h
    simp only [pureStepInstr, hx] at ha ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩
  case madLo t d x y z =>
    have hx := opnd_agree hb x (h.mono (by intro p hp; simp [hp]))
    have hy := opnd_agree hb y (h.mono (by intro p hp; simp [hp]))
    have hz := opnd_agree hb z (h.mono (by intro p hp; simp [hp]))
    simp only [pureStepInstr, hx, hy, hz] at ha ⊢
    (try split_ifs at ha ⊢) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha
    all_goals (obtain ⟨rfl, rfl⟩ := ha; exact ⟨[(_, _, _)], rfl, rfl, by simp [Instr.dsts]⟩)

end Sol.TcAny
