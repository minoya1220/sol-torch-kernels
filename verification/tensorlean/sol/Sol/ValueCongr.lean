import PtxSem.Symbolic.ValueEval

/-! Congruence lemmas and the `value_congr` tactic: a kernel's value function, built from instructions
that read no launch variable, depends only on its operands' values. The templates state this as
`UCongr`, `BCongr`, `TCongr`, `QCongr` or `HCongr` (one, two, three, four or six operands). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UnSym
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜] {env env' : Var → Option (Val 𝕜)} {M : Mem 𝕜}

theorem app1_congr' {f : Fn1} {a b : SymTerm} (h : a.evalVal env M = b.evalVal env' M) :
    (SymTerm.app1 f a).evalVal env M = (SymTerm.app1 f b).evalVal env' M := by
  simp only [SymTerm.evalVal, h]

theorem app2_congr' {f : Fn2} {a b c d : SymTerm}
    (hf : ∀ u v, Fn2.evalVal env M f u v = Fn2.evalVal env' M f u v)
    (h1 : a.evalVal env M = b.evalVal env' M) (h2 : c.evalVal env M = d.evalVal env' M) :
    (SymTerm.app2 f a c).evalVal env M = (SymTerm.app2 f b d).evalVal env' M := by
  simp only [SymTerm.evalVal, h1, h2, hf]

theorem selp_congr' {c c' a a' b b' : SymTerm}
    (hc : c.evalVal env M = c'.evalVal env' M) (ha : a.evalVal env M = a'.evalVal env' M)
    (hb : b.evalVal env M = b'.evalVal env' M) :
    (SymTerm.app3 .selp c a b).evalVal env M = (SymTerm.app3 .selp c' a' b').evalVal env' M := by
  simp only [SymTerm.evalVal, hc, ha, hb]

theorem const_congr' (z : ℤ) : (SymTerm.const z).evalVal env M = (SymTerm.const z).evalVal env' M := rfl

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

/-- Proves `UCongr 𝕜 u` (or its form for more operands) for a value function `u` built from `app1`,
`app2` and fused multiply-adds of operand-only functions, selects and constants. -/
macro "value_congr" : tactic => `(tactic| (
  intro env env' M
  intros
  repeat (first
    | assumption
    | exact Sol.UnSym.const_congr' _
    | apply Sol.UnSym.app1_congr'
    | apply Sol.UnSym.selp_congr'
    | apply Sol.UnSym.ffma_congr'
    | apply Sol.UnSym.ffmaMix_congr'
    | (refine Sol.UnSym.app2_congr' (fun u v => ?_) ?_ ?_; cases u <;> cases v <;> rfl))))
