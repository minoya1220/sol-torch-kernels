import Sol.Tc.TraceSim
import Sol.Tc.GemmBody

/-! # Literal values from evaluation (`#lit`)

`#lit n : T := e` evaluates `e` with the compiled code and defines `n` as the value written out
as a term (by `ToExpr`), so that the kernel reads it instead of computing it again. A `#lit`
definition is an ordinary definition: a theorem about `e` still needs `n = e` checked, or uses `n`
on its own. -/

open Lean Elab Command Meta
deriving instance Lean.ToExpr for Spec.Numerics.NonFinite
deriving instance Lean.ToExpr for PtxSem.Symbolic.ZTy
deriving instance Lean.ToExpr for Spec.Numerics.FloatFormat
deriving instance Lean.ToExpr for PtxSem.Symbolic.SpecElemTy
deriving instance Lean.ToExpr for PtxSem.Symbolic.RUn
deriving instance Lean.ToExpr for PtxSem.Symbolic.ZTy
deriving instance Lean.ToExpr for PtxSem.Symbolic.ZBin
deriving instance Lean.ToExpr for PtxSem.Symbolic.RBin
deriving instance Lean.ToExpr for PtxSem.Symbolic.TensorRef
deriving instance Lean.ToExpr for PtxSem.Symbolic.RedOp
deriving instance Lean.ToExpr for PtxSem.Symbolic.Fn3
deriving instance Lean.ToExpr for PtxSem.Symbolic.Fn2
deriving instance Lean.ToExpr for PtxSem.Symbolic.Fn1
deriving instance Lean.ToExpr for PtxSem.Symbolic.Var
deriving instance Lean.ToExpr for PtxSem.Symbolic.SymTerm
deriving instance Lean.ToExpr for PtxSem.Semantics.Stmt
deriving instance Lean.ToExpr for PtxSem.Symbolic.Reconstruct.PureCert.PureRegs
deriving instance Lean.ToExpr for Sol.Tc.SymTc.TSt

/-- `#lit n : T := e` evaluates `e` and defines `n` as the literal value. -/
elab "#lit " n:ident " : " ty:term " := " e:term : command => do
  liftTermElabM do
    let tyE ← Term.elabType ty
    let eE ← Term.elabTermEnsuringType e tyE
    Term.synthesizeSyntheticMVarsNoPostponing
    let eE ← instantiateMVars eE
    let tyE ← instantiateMVars tyE
    if tyE.hasMVar || tyE.hasLevelMVar then throwError "type has metavariables"
    let inst ← synthInstance (mkApp (mkConst ``Lean.ToExpr [Level.zero]) tyE)
    let f ← mkAppM ``Lean.ToExpr.toExpr #[eE]
    let v ← unsafe evalExpr Expr (mkConst ``Lean.Expr) f
    let _ := inst
    addAndCompile (Declaration.defnDecl (mkDefinitionValEx n.getId [] tyE v (ReducibilityHints.regular 0)
      DefinitionSafety.safe []))

