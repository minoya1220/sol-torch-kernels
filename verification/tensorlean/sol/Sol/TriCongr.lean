import Sol.UnCongr

/-! The `tcongr` tactic: a three-operand value function built from instructions that read no launch
variable depends only on its operands' values (`F32T.TCongr`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UnSym
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜}

theorem ffma_congr' {m : FMods} {t : FTy} {a b c a' b' c' : SymTerm}
    (h1 : a.evalVal env M = a'.evalVal env' M) (h2 : b.evalVal env M = b'.evalVal env' M)
    (h3 : c.evalVal env M = c'.evalVal env' M) :
    (SymTerm.app3 (.ffma m t) a b c).evalVal env M = (SymTerm.app3 (.ffma m t) a' b' c').evalVal env' M := by
  simp only [SymTerm.evalVal, h1, h2, h3]

theorem ffmaMix_congr' {m : FMods} {t1 t2 : FTy} {a b c a' b' c' : SymTerm}
    (h1 : a.evalVal env M = a'.evalVal env' M) (h2 : b.evalVal env M = b'.evalVal env' M)
    (h3 : c.evalVal env M = c'.evalVal env' M) :
    (SymTerm.app3 (.ffmaMix m t1 t2) a b c).evalVal env M =
      (SymTerm.app3 (.ffmaMix m t1 t2) a' b' c').evalVal env' M := by
  simp only [SymTerm.evalVal, h1, h2, h3]

end Sol.UnSym

/-- Proves `F32T.TCongr 𝕜 u` for a three-operand value function built from `app1`, `app2`, `ffma` (one type or mixed)
of operand-only functions, selects and constants. -/
macro "tcongr" : tactic => `(tactic| (
  intro env env' M x y z x' y' z' hx hy hz
  repeat (first
    | exact hx
    | exact hy
    | exact hz
    | exact Sol.UnSym.const_congr' _
    | apply Sol.UnSym.app1_congr'
    | apply Sol.UnSym.selp_congr'
    | apply Sol.UnSym.ffma_congr'
    | apply Sol.UnSym.ffmaMix_congr'
    | (refine Sol.UnSym.app2_congr' (fun u v => ?_) ?_ ?_; cases u <;> cases v <;> rfl))))
