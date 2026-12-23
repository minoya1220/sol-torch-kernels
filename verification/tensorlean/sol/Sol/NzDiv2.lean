import Sol.NzDiv

/-!
# Two divisors the forked totality check accepts

The kernels with two outer dimensions divide by two parameters: the window count and the first outer
size. Both registers are rewritten to `posTerm32` (`NzDiv.lean`), which has the same value when the
parameter is in `[1, 2^31)`.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.StepVal

namespace Sol

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Rewrite the 32-bit parameters at offsets `o₁` and `o₂`, read as is, to `posTerm32`. -/
def nzRewrite2 (o₁ o₂ : Nat) : SymTerm → SymTerm
  | .var (.param o .w32) =>
    if o = o₁ ∨ o = o₂ then posTerm32 (.var (.param o .w32)) else .var (.param o .w32)
  | t => t

theorem regMapSound_nzRewrite2 {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {o₁ o₂ : Nat} {z₁ z₂ : ℤ}
    (hp₁ : envV (.param o₁ .w32) = some (.int z₁)) (h1₁ : 1 ≤ z₁) (h2₁ : z₁ < 2 ^ 31)
    (hp₂ : envV (.param o₂ .w32) = some (.int z₂)) (h1₂ : 1 ≤ z₂) (h2₂ : z₂ < 2 ^ 31) :
    RegMapSound (nzRewrite2 o₁ o₂) envV M₀ := by
  intro τ t v hr
  unfold nzRewrite2
  split
  · rename_i o
    split_ifs with ho
    · rcases ho with rfl | rfl
      · have ht : (SymTerm.var (.param o .w32)).evalVal envV M₀ = some (.int z₁) := hp₁
        exact readsVal_of_eval_eq hr ht (posTerm32_eval envV M₀ ht h1₁ h2₁) rfl rfl rfl rfl rfl rfl rfl
      · have ht : (SymTerm.var (.param o .w32)).evalVal envV M₀ = some (.int z₂) := hp₂
        exact readsVal_of_eval_eq hr ht (posTerm32_eval envV M₀ ht h1₂ h2₂) rfl rfl rfl rfl rfl rfl rfl
    · exact hr
  · exact hr

end Sol
