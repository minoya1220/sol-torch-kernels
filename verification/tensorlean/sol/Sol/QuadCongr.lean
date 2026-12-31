import PtxSem.Symbolic.ValueEval

/-! A four-operand congruence class, for the value stored in one 32-bit cell of a 16-bit two-input
kernel (two elements of each input). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UsBB

/-- `u`'s value depends only on its operands' values, not on the launch's variables. -/
def QCongr (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (u : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) : Prop :=
  ∀ (env env' : Var → Option (Val 𝕜)) (M : Mem 𝕜) (x y z w x' y' z' w' : SymTerm),
    x.evalVal env M = x'.evalVal env' M → y.evalVal env M = y'.evalVal env' M →
    z.evalVal env M = z'.evalVal env' M → w.evalVal env M = w'.evalVal env' M →
      (u x y z w).evalVal env M = (u x' y' z' w').evalVal env' M

end Sol.UsBB
