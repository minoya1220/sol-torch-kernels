import Sol.RowSumTree

/-!
# Constant folding through three-operand terms

`foldC3` is `Sol.RowSum.foldC` with a case for `fma` and `selp`, so that the address terms inside
them fold to constants too (other three-operand terms are folded only as a whole). `foldC3_eval`: folding keeps the value.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge Sol.WarpEnv

namespace Sol.RowSum

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- An `fma` or a `selp`. -/
def isFma : Fn3 → Bool
  | .ffma .. => true
  | .selp => true
  | _ => false

def foldC3 (ce : Var → Option ℤ) : SymTerm → SymTerm
  | .app1 f a => match (SymTerm.app1 f a).eval ce with
    | some z => .const z
    | none => .app1 f (foldC3 ce a)
  | .app2 f a b => match (SymTerm.app2 f a b).eval ce with
    | some z => .const z
    | none => .app2 f (foldC3 ce a) (foldC3 ce b)
  | .app3 f a b c => match (SymTerm.app3 f a b c).eval ce with
    | some z => .const z
    | none => if isFma f then .app3 f (foldC3 ce a) (foldC3 ce b) (foldC3 ce c) else .app3 f a b c
  | t => match t.eval ce with
    | some z => .const z
    | none => t

theorem foldC3_eval {ce : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hce : ConcSound ce envV M₀) : ∀ t : SymTerm, (foldC3 ce t).evalVal envV M₀ = t.evalVal envV M₀
  | .app1 f a => by
    unfold foldC3; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · simp only [SymTerm.evalVal, foldC3_eval hce a]
  | .app2 f a b => by
    unfold foldC3; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · simp only [SymTerm.evalVal, foldC3_eval hce a, foldC3_eval hce b]
  | .app3 f a b c => by
    unfold foldC3; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · split
      · rename_i h
        match f, h with
        | .ffma o ty, _ => simp only [SymTerm.evalVal, foldC3_eval hce a, foldC3_eval hce b, foldC3_eval hce c]
        | .selp, _ => simp only [SymTerm.evalVal, foldC3_eval hce a, foldC3_eval hce b, foldC3_eval hce c]
      · rfl
  | .const _ | .var _ | .unknown => by
    unfold foldC3; split
    · rename_i z hz; rw [SymTerm.evalVal_of_eval M₀ hce.var hce.cell _ hz]; rfl
    · rfl

end Sol.RowSum

#print axioms Sol.RowSum.foldC3_eval
