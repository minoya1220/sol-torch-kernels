import Sol.NzDiv

/-!
# A shifted grid dimension as a divisor

The row-sum kernel from the reduction builder divides by `nctaid.y << 5` (`div.u32`). With the
launch precondition `1 ≤ nctaid.y < 2^26`, a register holding that term is rewritten to
`posTerm32` of it (`NzDiv.lean`), which has the same value (`32 * nctaid.y`, in `[32, 2^31)`) and which
the forked totality check accepts as a divisor that is never zero.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.StepVal

namespace Sol

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `nctaid.y << 5` as the executor builds it from `shl.b32 %r, %nctaid.y, 5`. -/
def gridY32 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .nctaidY)) (.const 5)

/-- Rewrite `nctaid.y << 5` to `posTerm32` of itself; leave every other term as it is. -/
def nzShlRewrite (t : SymTerm) : SymTerm :=
  if t = gridY32 then posTerm32 gridY32 else t

theorem gridY32_eval (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) {z : ℤ}
    (hy : envV (.sreg .nctaidY) = some (.int z)) (h1 : 1 ≤ z) (h2 : z < 2 ^ 26) :
    gridY32.evalVal envV M₀ = some (.int (32 * z)) := by
  simp only [gridY32, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some]
  rw [hy, Option.bind_some]
  rw [Fn2.evalVal_int (by rfl) (by intro s w h; cases h)]
  simp only [Fn2.eval, Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
  norm_num
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  ring

theorem regMapSound_nzShlRewrite {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {z : ℤ}
    (hy : envV (.sreg .nctaidY) = some (.int z)) (h1 : 1 ≤ z) (h2 : z < 2 ^ 26) :
    RegMapSound nzShlRewrite envV M₀ := by
  intro τ t v hr
  unfold nzShlRewrite
  split_ifs with ht
  · subst ht
    have he := gridY32_eval envV M₀ hy h1 h2
    exact readsVal_of_eval_eq hr he (posTerm32_eval envV M₀ he (by omega) (by omega))
      rfl rfl rfl rfl rfl rfl rfl
  · exact hr

end Sol
