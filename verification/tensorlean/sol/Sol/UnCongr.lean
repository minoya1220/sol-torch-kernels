import Sol.UnSymTheorem

/-! Congruence lemmas and the `ucongr` tactic: an op's value function, built from instructions that
read no launch variable, depends only on its operand's value (`UnSym.UCongr`). -/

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

end Sol.UnSym

/-- Proves `UCongr 𝕜 u` for a value function `u` built from `app1`, `app2` of operand-only functions
and constants. -/
macro "ucongr" : tactic => `(tactic| (
  intro env env' M x y h
  repeat (first
    | exact h
    | exact Sol.UnSym.const_congr' _
    | apply Sol.UnSym.app1_congr'
    | apply Sol.UnSym.selp_congr'
    | (refine Sol.UnSym.app2_congr' (fun u v => ?_) ?_ ?_; cases u <;> cases v <;> rfl))))
