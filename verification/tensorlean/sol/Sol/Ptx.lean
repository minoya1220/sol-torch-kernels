import Reconstruct.StmtElab

/-! # `stmt% src`: the structured form of a PTX file's only kernel

`stmt_of% src "entry"` needs the kernel's mangled name. Each PTX file here holds one kernel, so `stmt%` reads the
name from the file, and fails if the file has more or fewer than one `.entry`. -/

open Lean Elab Term Meta in
elab "stmt% " src:term:max : term => do
  let text ← unsafe evalExpr String (mkConst ``String) (← instantiateMVars (← elabTermEnsuringType src (mkConst ``String)))
  let [_, rest] := text.splitOn ".entry " | throwError "stmt%: the PTX must hold exactly one .entry"
  let name := Syntax.mkStrLit (rest.takeWhile fun c => c.isAlphanum || c == '_' || c == '$').toString
  elabTerm (← `(stmt_of% $src $name)) none
