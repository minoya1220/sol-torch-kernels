import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open Sol.IntEval

/-!
# `#stored_values`: a kernel's value functions, read off the executor

`gen/gen_instance.py` runs this to write an instance file. It proves nothing: the instance's `pathsOk` checks
the printed functions.
-/

namespace Sol.Record
open Lean Elab Meta Command

unsafe def evalStmtImpl (e : Expr) : MetaM Stmt := evalExpr Stmt (mkConst ``Stmt) e
@[implemented_by evalStmtImpl] opaque evalStmt (e : Expr) : MetaM Stmt

/-- `t` with the terms of `xs` replaced by the variables beside them. -/
partial def generalize (xs : List (SymTerm × Expr)) (t : SymTerm) : Expr :=
  match xs.find? (·.1 == t) with
  | some (_, x) => x
  | none => match t with
    | .app1 f a => mkApp2 (mkConst ``SymTerm.app1) (toExpr f) (generalize xs a)
    | .app2 f a b => mkApp3 (mkConst ``SymTerm.app2) (toExpr f) (generalize xs a) (generalize xs b)
    | .app3 f a b c => mkApp4 (mkConst ``SymTerm.app3) (toExpr f) (generalize xs a) (generalize xs b) (generalize xs c)
    | _ => raw t

/-- `#stored_values kernel sample body` prints the value functions of another kernel of the template, for its
instance file (`gen/gen_instance.py`). Where windows or lanes store different functions it prints each one. -/
elab "#stored_values " k:ident s:ident b:ident : command => liftTermElabM do
  let S := { ← evalSample (mkConst (← realizeGlobalConstNoOverload s)) with
    body := ← evalStmt (mkConst (← realizeGlobalConstNoOverload b)) }
  let some (full, _) := trace S (fun _ => false) [] initPureRegs0 S.body | throwError "no full window"
  let some (tail, _) := trace S (· == 1) [] initPureRegs0 S.body | throwError "no tail"
  let some rec := (← getConstInfo (← realizeGlobalConstNoOverload k)).value? | throwError "{k} is not a definition"
  lambdaTelescope rec fun us rec => do
    let mut done : Array String := #[]
    for (path, run) in [(4, full), (5, tail)] do
      let some (_, writes) := (rec.getAppArgs[path]!.getAppArgs[1]!).listLit? | throwError "{k} has no list of writes"
      unless writes.length == run.writes.length do throwError "the kernel has {run.writes.length} writes, not {writes.length}"
      for (w, x, j) in writes.zip run.writes.zipIdx do
        let v := w.appArg!
        let some u := us.idxOf? v.getAppFn | throwError "the template's stored value is not a value function"
        let args ← v.getAppArgs.filterM fun a => return (← inferType a).isConstOf ``SymTerm
        let names := if args.size ≤ 3 then ["x", "y", "z"] else (List.range args.size).map (s!"x{·}")
        let text ← withLocalDeclsDND ((names.take args.size).toArray.map fun n => (.mkSimple n, mkConst ``SymTerm)) fun xs => do
          let ts ← args.mapM fun a => (evalNode a : MetaM SymTerm)
          return s!"{← ppExpr (generalize (ts.zip xs).toList x.val)}"
        let lane := if v.getAppArgs.size > args.size then s!" (lane {j})" else ""
        let line := s!"{← us[u]!.fvarId!.getUserName}{lane} ({" ".intercalate (names.take args.size)}) := {text.replace "\n" " "}"
        unless done.contains line do done := done.push line
    logInfo ("\n".intercalate done.toList)

end Sol.Record
