import Sol.UnCongr

/-! A four-operand congruence class, for the value stored in one 32-bit cell of a 16-bit two-input
kernel (two elements of each input), and the tactic that proves it. -/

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

/-- Proves `Sol.UsBB.QCongr 𝕜 u` for a four-operand value function built from `app1`, `app2` of
operand-only functions, selects and constants. -/
macro "qcongr" : tactic => `(tactic| (
  intro env env' M x y z w x' y' z' w' hx hy hz hw
  repeat (first
    | exact hx
    | exact hy
    | exact hz
    | exact hw
    | exact Sol.UnSym.const_congr' _
    | apply Sol.UnSym.app1_congr'
    | apply Sol.UnSym.selp_congr'
    | (refine Sol.UnSym.app2_congr' (fun u v => ?_) ?_ ?_; cases u <;> cases v <;> rfl))))
