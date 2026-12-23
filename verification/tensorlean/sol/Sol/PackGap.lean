import PtxSem.Symbolic.MetaTheory.StepSoundVal

/-!
# Why TensorLean's executor cannot accept `pack` of a loaded word as things stand

TensorLean relates a symbolic value `u` to the concrete value `v` of a register by `Val.Agree`: `u = v`,
or `u` is the integer that packs two integral halves of a concrete `.pair` (`intPair`). The executor
accepts `pack` (`mov.b64 %rd, {%r1, %r2}`) only when both operands are float-producing terms
(`isDataNonIntTerm`), and refuses a word just loaded from memory, whose kind is unknown.

The refusal is needed, not just conservative. A 32-bit operand whose symbolic value is the integer `a`
may hold, concretely, a pair of 16-bit halves (`intPair`). If the other operand is a float, the
symbolic pack is `.pair (.int a) x` while the register holds `.pair (.pair ..) x`, and no `Val.Agree`
relates the two: `Agree` has no constructor that compares pairs half by half. So the value rule for
packing arbitrary loaded words is false for TensorLean's current `Val.Agree`; it needs a componentwise
pair case added to `Val.Agree` (and every lemma by cases on it updated), not only a new executor case.
-/

set_option linter.unusedSectionVars false

namespace Sol.PackGap
open PtxSem.Semantics PtxSem.Symbolic

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The 32-bit operand: symbolic `0`, concretely a pair of two 16-bit zeros. They agree. -/
theorem lo_agrees : Val.Agree (𝕜 := 𝕜) .w32 (.int 0) (.pair (.int 0) (.int 0)) := by
  have h := Val.Agree.intPair (𝕜 := 𝕜) .w32 .w16 rfl (a := 0) (b := 0)
    (.refl .w16 (.int 0)) (.refl .w16 (.int 0)) (by norm_num) (by norm_num)
  simpa using h

/-- The packed results cannot agree: symbolic `.pair (.int 0) x` against concrete
`.pair (.pair (.int 0) (.int 0)) x`, for any float `x`. -/
theorem pack_values_disagree (x : Val 𝕜) :
    ¬ Val.Agree .w64 (.pair (.int 0) x) (.pair (.pair (.int 0) (.int 0)) x) := by
  intro h
  cases h

/-- The symbolic pack of the integer `0` and an fp32 float is `.pair (.int 0) (.num .fp32 x)`
(TensorLean's `Fn2.evalVal` runs the concrete `pack` when an operand is not an integer). -/
theorem symbolic_pack (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : ExtReal 𝕜) :
    Fn2.evalVal envV M₀ (.pack .b64) (.int 0) (.num .fp32 x) = some (.pair (.int 0) (.num .fp32 x)) := by
  rfl

/-- Together: the operands agree with their registers, the symbolic pack has a value, and that value
agrees with no concrete result the register can hold after `pack`. -/
theorem pack_rule_fails (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (x : ExtReal 𝕜) :
    Val.Agree (𝕜 := 𝕜) .w32 (.int 0) (.pair (.int 0) (.int 0)) ∧
    Val.Agree (𝕜 := 𝕜) .w32 (.num .fp32 x) (.num .fp32 x) ∧
    ∃ u, Fn2.evalVal envV M₀ (.pack .b64) (.int 0) (.num .fp32 x) = some u ∧
      ¬ Val.Agree .w64 u (.pair (.pair (.int 0) (.int 0)) (.num .fp32 x)) :=
  ⟨lo_agrees, .refl _ _, _, symbolic_pack envV M₀ x, pack_values_disagree _⟩

end Sol.PackGap
