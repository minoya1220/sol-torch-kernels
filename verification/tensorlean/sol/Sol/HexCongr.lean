import PtxSem.Symbolic.ValueEval

/-! A six-operand congruence class, for the value stored in one 32-bit cell of a 16-bit three-input
kernel (two elements of each input). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.T16S

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def HCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y z x₁ y₁ z₁ x' y' z' x₁' y₁' z₁' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
    z.evalVal env M = z'.evalVal env' M → x₁.evalVal env M = x₁'.evalVal env' M →
    y₁.evalVal env M = y₁'.evalVal env' M → z₁.evalVal env M = z₁'.evalVal env' M →
      (u x y z x₁ y₁ z₁).evalVal env M = (u x' y' z' x₁' y₁' z₁').evalVal env' M

end Sol.T16S
