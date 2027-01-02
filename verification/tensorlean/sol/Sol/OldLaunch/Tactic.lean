import Sol.GridCore

/-!
# `launch_same`: a launch structure says the same as its former, longer form
-/

open PtxSem.Semantics Sol IntEval

/-- For each local `0 ≤ s`, adds that the offsets which launches multiply by `s` are not negative. -/
elab "offsets_nonneg" : tactic => Lean.Elab.Tactic.withMainContext do
  let id := Lean.mkIdent
  for d in ← Lean.getLCtx do
    let ty ← Lean.instantiateMVars d.type
    if d.isImplementationDetail || !ty.isAppOfArity ``LE.le 4 then continue
    unless (ty.getArg! 2).int? == some 0 && (ty.getArg! 3).isFVar do continue
    let s ← Lean.Elab.Term.exprToSyntax d.toExpr
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      have hW : 1 ≤ $(id `W) := by assumption
      have hT : 0 ≤ $(id `T) := by assumption
      have := qle hW hT $s
      have := mul_nonneg (le_trans zero_le_one hW) $s
      try have hS : 1 ≤ $(id `S0) := by assumption
      try have := mul_nonneg (sub_nonneg.2 hS) $s
      try have := qle hS (Int.ediv_nonneg hT (le_trans zero_le_one hW)) $s
      clear hW hT)))

/-- Splits conjunctions and proves each part. -/
macro "refine_ands" : tactic => `(tactic| (
  repeat' with_reducible refine And.intro ?_ ?_
  all_goals first
    | assumption
    | omega
    | (simp only [mul_assoc] at *; omega)
    | exact List.forall_mem_nil _))

/-- Proves `F32Launch L G a b … ↔ OldLaunch L G a b …`: the fields of each side follow from those of the other by linear
arithmetic. -/
macro "launch_same" : tactic => `(tactic| (
  constructor <;> intro h <;> obtain ⟨⟩ := h
  · have hl := Params.Loaded.load (by assumption)
    simp only [$(Lean.mkIdent `params):ident, List.forall_mem_cons, Width.bits] at hl
    casesm* Params.Loaded _ _ _, Sizes _ _ _, Rows _ _ _ _ _ _, _ ∧ _
    constructor <;> first | assumption | omega | (simp only [mul_assoc] at *; omega)
  · offsets_nonneg
    constructor
    case loaded =>
      refine ⟨by assumption, by assumption, by assumption, by assumption, ?_⟩
      simp only [$(Lean.mkIdent `params):ident, List.forall_mem_cons, Width.bits]
      refine_ands
    all_goals first
      | assumption
      | exact ⟨by assumption, by assumption⟩
      | (constructor <;> refine_ands)
      | (simp only [mul_assoc] at *; omega)))
