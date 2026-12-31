import Sol.PathCheck
import Reconstruct.StmtElab
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert Sol.IntEval

/-!
# `record_paths`: a template's paths, recorded from one of its kernels

`record_paths kernel (ut : SymTerm → SymTerm → SymTerm := …) from sample` runs the symbolic executor on the
kernel `sample.body`, once along the full window's path and once along the tail's, and defines `kernel ut` as
the `Split` that holds what the two runs did. The sample's stored values become applications of `ut`, so that
one record serves every kernel of the template.

The command proves nothing. `Split.check` compares the record with each kernel's own runs in the Lean kernel.

Each integer term gets a name `N.n5` (operands first), so that later proofs treat it once. The thread index, the
window and the row are `N.nT`, `N.nR` and `N.nQ`.
-/

namespace Sol

/-- The kernel that a template's records come from: its body, its parameters, the offsets of the window counts
(per row, in all) and of a second divisor, the elements per window, and the width of a tail element's write. -/
structure Sample where
  body : Stmt
  ps : List ParamSpec
  offW : ℕ
  offT : ℕ
  K : ℕ
  w : Width := .w32
  offS : ℕ := offW
  /-- More terms to name, such as a row's offset in an array with two outer dimensions. -/
  names : List (String × SymTerm) := []

namespace Record

open Lean Elab Meta Command

deriving instance ToExpr for Width, Basic, ITy, SReg, PackTy, IRnd, FRnd, FMods, FTy, CTy, FUn, IUn, IBin, Cmp, PBin, FBin

instance : ToExpr Var where
  toTypeExpr := mkConst ``Var
  toExpr
    | .tid => mkAppN (mkConst ``Var.tid) #[]
    | .param o w => mkAppN (mkConst ``Var.param) #[toExpr o, toExpr w]
    | .sreg r => mkAppN (mkConst ``Var.sreg) #[toExpr r]
    | _ => panic! "record_paths: a Var that no elementwise kernel uses"

instance : ToExpr Fn1 where
  toTypeExpr := mkConst ``Fn1
  toExpr
    | .iun f t => mkAppN (mkConst ``Fn1.iun) #[toExpr f, toExpr t]
    | .cvt a b c d e => mkAppN (mkConst ``Fn1.cvt) #[toExpr a, toExpr b, toExpr c, toExpr d, toExpr e]
    | .lo p => mkAppN (mkConst ``Fn1.lo) #[toExpr p]
    | .hi p => mkAppN (mkConst ``Fn1.hi) #[toExpr p]
    | .pnot => mkAppN (mkConst ``Fn1.pnot) #[]
    | .cvtData r m d s v w => mkAppN (mkConst ``Fn1.cvtData) #[toExpr r, toExpr m, toExpr d, toExpr s, toExpr v, toExpr w]
    | .fun1 f m t => mkAppN (mkConst ``Fn1.fun1) #[toExpr f, toExpr m, toExpr t]
    | .initCell w => mkAppN (mkConst ``Fn1.initCell) #[toExpr w]
    | _ => panic! "record_paths: a Fn1 that no elementwise kernel uses"

instance : ToExpr Fn2 where
  toTypeExpr := mkConst ``Fn2
  toExpr
    | .ibin f t => mkAppN (mkConst ``Fn2.ibin) #[toExpr f, toExpr t]
    | .shl t => mkAppN (mkConst ``Fn2.shl) #[toExpr t]
    | .shr t => mkAppN (mkConst ``Fn2.shr) #[toExpr t]
    | .mulWide t => mkAppN (mkConst ``Fn2.mulWide) #[toExpr t]
    | .setp c t => mkAppN (mkConst ``Fn2.setp) #[toExpr c, toExpr t]
    | .pbin f => mkAppN (mkConst ``Fn2.pbin) #[toExpr f]
    | .pack p => mkAppN (mkConst ``Fn2.pack) #[toExpr p]
    | .packD p => mkAppN (mkConst ``Fn2.packD) #[toExpr p]
    | .fbin f m t => mkAppN (mkConst ``Fn2.fbin) #[toExpr f, toExpr m, toExpr t]
    | .fsetp c u t h => mkAppN (mkConst ``Fn2.fsetp) #[toExpr c, toExpr u, toExpr t, toExpr h]
    | .cvtPack t => mkAppN (mkConst ``Fn2.cvtPack) #[toExpr t]
    | _ => panic! "record_paths: a Fn2 that no elementwise kernel uses"

instance : ToExpr Fn3 where
  toTypeExpr := mkConst ``Fn3
  toExpr
    | .madLo t => mkAppN (mkConst ``Fn3.madLo) #[toExpr t]
    | .madWide t => mkAppN (mkConst ``Fn3.madWide) #[toExpr t]
    | .bfe t => mkAppN (mkConst ``Fn3.bfe) #[toExpr t]
    | .selp => mkAppN (mkConst ``Fn3.selp) #[]
    | .prmt => mkAppN (mkConst ``Fn3.prmt) #[]
    | .ffma m t => mkAppN (mkConst ``Fn3.ffma) #[toExpr m, toExpr t]
    | .ffmaMix m t s => mkAppN (mkConst ``Fn3.ffmaMix) #[toExpr m, toExpr t, toExpr s]
    | _ => panic! "record_paths: a Fn3 that no elementwise kernel uses"

/-- Runs `s`, taking the decision `pick i` at the `i`-th branch that the executor cannot merge. Returns the
result and the guards decided. -/
partial def trace (S : Sample) (pick : ℕ → Bool) (gs : List SymTerm) (pr : PureRegs) :
    Stmt → Option (PureExecResult × List SymTerm)
  | .seq a b => do
    let (o₁, g₁) ← trace S pick gs pr a
    let (o₂, g₂) ← trace S pick g₁ o₁.regs b
    pure (⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩, g₂)
  | .ite c a b =>
    match pureExecStmt block S.ps pr (.ite c a b) with
    | some r => some (r, gs)
    | none => trace S pick (gs ++ [pr.guard c]) pr (if pick gs.length then a else b)
  | .instr gi => (pureExecStmt block S.ps pr (.instr gi)).map fun r =>
      ({ r with regs := mapRegs (nzRewrite2 S.offW S.offS) r.regs }, gs)
  | s => (pureExecStmt block S.ps pr s).map (·, gs)

/-- Whether a term reads memory. -/
def reads : SymTerm → Bool
  | .app1 (.initCell _) _ => true
  | .app1 _ a => reads a
  | .app2 _ a b => reads a || reads b
  | .app3 _ a b c => reads a || reads b || reads c
  | _ => false

/-- The terms named so far. -/
abbrev Names := Array (SymTerm × Name)

def define (n : Name) (type value : Expr) : MetaM Expr := do
  addAndCompile (.defnDecl { name := n, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  return mkConst n

/-- `t` written out. -/
def raw : SymTerm → Expr
  | .const z => mkApp (mkConst ``SymTerm.const) (toExpr z)
  | .var v => mkApp (mkConst ``SymTerm.var) (toExpr v)
  | .unknown => mkConst ``SymTerm.unknown
  | .app1 f a => mkApp2 (mkConst ``SymTerm.app1) (toExpr f) (raw a)
  | .app2 f a b => mkApp3 (mkConst ``SymTerm.app2) (toExpr f) (raw a) (raw b)
  | .app3 f a b c => mkApp4 (mkConst ``SymTerm.app3) (toExpr f) (raw a) (raw b) (raw c)

/-- `t` with its integer subterms by name. -/
partial def named (ns : Name) (t : SymTerm) : StateT Names MetaM Expr := do
  if let some (_, e) := (← get).find? (·.1 == t) then return mkConst e
  let e ← match t with
    | .const _ | .var _ | .unknown => return raw t
    | .app1 f a => pure <| mkApp2 (mkConst ``SymTerm.app1) (toExpr f) (← named ns a)
    | .app2 f a b => pure <| mkApp3 (mkConst ``SymTerm.app2) (toExpr f) (← named ns a) (← named ns b)
    | .app3 f a b c => pure <| mkApp4 (mkConst ``SymTerm.app3) (toExpr f) (← named ns a) (← named ns b) (← named ns c)
  if reads t then return e
  -- the names given in advance have a letter, `nT`
  let i := ((← get).filter (·.2.getString!.toList[1]!.isDigit)).size
  let n := ns ++ .mkSimple s!"n{i}"
  modify (·.push (t, n))
  define n (mkConst ``SymTerm) e

/-- The `j`-th stored value `v`, with the sample's value function `rep` replaced by `u`. A value function whose
first argument is a number takes `j`. -/
def abstractValue (u rep v : Expr) (j : ℕ) : MetaM Expr := do
  let t ← inferType rep
  if !t.isArrow then return v.replace fun e => if e == rep then some u else none
  let (u, rep) := if t.bindingDomain!.isConstOf ``Nat then (mkApp u (toExpr j), mkApp rep (toExpr j)) else (u, rep)
  let (ms, _, _) ← forallMetaTelescope (← inferType rep)
  unless ← withTransparency .instances <| isDefEq (← whnf (rep.beta ms)) v do
    throwError "record_paths: the stored value{indentExpr v}\nis not an application of{indentExpr rep}"
  return mkAppN u (← ms.mapM instantiateMVars)

unsafe def evalSampleImpl (e : Expr) : MetaM Sample := evalExpr Sample (mkConst ``Sample) e
@[implemented_by evalSampleImpl] opaque evalSample (e : Expr) : MetaM Sample

syntax valueArg := " (" ident " : " term " := " term ")"
syntax pathFns := &" full " ident &" tail " ident

/-- See the module's text. With two value functions, `full vt tail ut` names the one that each path stores. -/
elab doc?:(docComment)? "record_paths " n:ident args:valueArg* sel:(pathFns)? " from " s:ident : command =>
  liftTermElabM do
  let ns := (← getCurrNamespace) ++ `N
  let sName ← realizeGlobalConstNoOverload s
  let S ← evalSample (mkConst sName)
  let some (full, fullGs) := trace S (fun _ => false) [] initPureRegs0 S.body | throwError "record_paths: no full window"
  let some (tail, tailGs) := trace S (· == 1) [] initPureRegs0 S.body | throwError "record_paths: no tail"
  -- the value functions as variables, with the sample's own
  let us ← args.mapM fun a => do
    let `(valueArg| ($u:ident : $t := $v)) := a | throwUnsupportedSyntax
    let t ← Term.elabType t
    let v ← Term.elabTermEnsuringType v t
    Term.synthesizeSyntheticMVarsNoPostponing
    return (u.getId, ← instantiateMVars t, ← instantiateMVars v)
  withLocalDeclsDND (us.map fun u => (u.1, u.2.1)) fun xs => do
    let find (x : Name) : TermElabM (Option (Expr × Expr)) := do
      let some i := us.findIdx? (·.1 == x) | throwError "record_paths: no value function {x}"
      return some (xs[i]!, us[i]!.2.2)
    let (uF, uT) ← match sel with
      | some sel =>
        let `(pathFns| full $a tail $b) := sel | throwUnsupportedSyntax
        pure (← find a.getId, ← find b.getId)
      | none =>
        if us.size > 1 then throwError "record_paths: say which value function each path stores, `full vt tail ut`"
        let u := if us.isEmpty then none else some (xs[0]!, us[0]!.2.2); pure (u, u)
    let term := mkConst ``SymTerm
    let value (u : Option (Expr × Expr)) (v : SymTerm) (j : ℕ) : StateT Names MetaM Expr := do
      let v ← named ns v
      match u with | some (x, rep) => abstractValue x rep v j | none => return v
    let path (u : Option (Expr × Expr)) (r : PureExecResult) (tbl : List (SymTerm × Bool)) (w : Width) :
        StateT Names MetaM Expr := do
      let tbl ← tbl.mapM fun (g, b) => do mkAppM ``Prod.mk #[← named ns g, toExpr b]
      let W ← r.writes.zipIdx.mapM fun (x, j) => do
        return mkApp4 (mkConst ``SymGlobalWrite.mk) (← named ns x.guard) (← named ns x.addr) (toExpr x.width) (← value u x.val j)
      let R ← r.reads.mapM fun x => do
        return mkApp3 (mkConst ``SymGlobalRead.mk) (← named ns x.guard) (← named ns x.addr) (toExpr x.width)
      let B ← r.stvBases.mapM fun x => do
        return mkApp3 (mkConst ``SymStvBase.mk) (← named ns x.addr) (toExpr x.width) (toExpr x.len)
      let G ← r.iteGuards.mapM (named ns)
      return mkAppN (mkConst ``Path.mk) #[← mkListLit (← mkAppM ``Prod #[term, mkConst ``Bool]) tbl, ← mkListLit (mkConst ``SymGlobalWrite) W,
        ← mkListLit (mkConst ``SymGlobalRead) R, ← mkListLit (mkConst ``SymStvBase) B, ← mkListLit term G, toExpr w]
    let mut known : Names := #[]
    let extra := [("nT", tT), ("nR", rT S.offW), ("nQ", q'T S.offW)] ++ S.names
    for (nm, t) in extra do known := known.push (t, ns ++ .mkSimple nm)
    let build : StateT Names MetaM Expr := do
      let F ← path uF full (fullGs.map (·, false)) (full.writes.head?.map (·.width) |>.getD .w32)
      let T ← path uT tail (tailGs.take 2 |>.zip [false, true]) S.w
      let gs ← mkListLit term (← (tailGs.drop 2).mapM (named ns))
      let some fields := (← unfoldDefinition? (mkConst sName)).map (·.getAppArgs) | throwError "record_paths: {s} is not a definition"
      return mkAppN (mkConst ``Split.mk) #[fields[1]!, toExpr S.offW, toExpr S.offT, toExpr S.K, F, T, gs,
        toExpr (tail.reads.length / S.K), toExpr S.offS]
    -- the named terms first: a name's own definition uses no name
    for (nm, t) in extra do discard <| define (ns ++ .mkSimple nm) term (raw t)
    let (k, _) ← build.run known
    let name := (← getCurrNamespace) ++ n.getId
    discard <| define name (← mkForallFVars xs (mkConst ``Split)) (← mkLambdaFVars xs k)
    if let some d := doc? then addDocStringCore name (← getDocStringText d)
end Record
end Sol
