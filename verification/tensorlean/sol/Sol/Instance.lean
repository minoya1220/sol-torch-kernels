import Reconstruct.StmtElab
import Sol.ValueCongr

/-!
# `instance_of`: one kernel's theorem from its template

An instance file defines a kernel's `body` (the structured PTX) and its value functions (what the
kernel stores, as a term in the input elements). Then

`instance_of binop_f32_every_element ut`

adds these theorems to the file's namespace, each checked by the Lean kernel:

* `ut_congr`, for each value function `ut` (or each lane's): its value depends only on its operands' values;
* `pathsOk`: the kernel's runs match the template's records, each field by `decide`;
* `every_element`: the template's theorem with this `body` and these value functions filled in. Its
  statement is the template's, without the two hypotheses that the lemmas above prove.

It fails if `every_element` rests on any axiom besides `propext`, `Classical.choice` and `Quot.sound`,
and prints the axioms it uses.
-/

namespace Sol.Instance
open Lean Elab Command Term Meta

/-- Proves `type` with the tactic `tac` and adds it as the theorem `name`. -/
def addTheorem (name : Name) (type : Expr) (tac : TSyntax `tactic) : TermElabM Unit := do
  let value ← withDeclName name do
    let v ← elabTermEnsuringType (← `(by $tac:tactic)) type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  addDecl (.thmDecl { name, levelParams := [], type, value })

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `instance_of T u₁ … uₙ` adds `uᵢ_congr`, `pathsOk` and `every_element` for the template theorem `T`,
the kernel `body` and the value functions `uᵢ` of the current namespace. -/
elab "instance_of " tmpl:ident vals:(ppSpace colGt ident)* : command => do
  let ns ← getCurrNamespace
  let paths := ns ++ `pathsOk
  let main := ns ++ `every_element
  let limits (c : Core.Context) := { c with maxHeartbeats := 0, maxRecDepth := 100000, options := maxHeartbeats.set c.options 0 }
  liftTermElabM <| withTheReader Core.Context limits do
    let tmplName ← realizeGlobalConstNoOverloadWithInfo tmpl
    let body : Expr := Lean.mkConst (ns ++ `body)
    let vals : Array Expr := vals.map fun (v : TSyntax `ident) => Lean.mkConst (ns ++ v.getId)
    forallTelescope (← getConstInfo tmplName).type fun xs concl => do
      -- the template's variables for the kernel and its value functions are the arguments of `PathsOk`
      let hyps ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isInstImplicit
      let some hP ← hyps.findM? fun x => return (← inferType x).getAppFn.constName?.any (·.getString! == "PathsOk")
        | throwError "{tmplName} has no `PathsOk` hypothesis"
      let vars := (← inferType hP).getAppArgs
      unless vars.size == vals.size + 1 do throwError "{tmplName} takes {vars.size - 1} value functions"
      let fill (e : Expr) : Expr := e.replaceFVars vars (#[body] ++ vals)
      let mut old := vars.push hP
      let mut new := (#[body] ++ vals).push (Lean.mkConst paths)
      addTheorem paths (fill (← inferType hP)) (← `(tactic| (constructor <;> decide +kernel)))
      for x in hyps do
        let ty ← inferType x
        let isCongr := (ty.find? fun e => e.constName?.any (·.getString!.endsWith "Congr")).isSome
        unless x != hP && isCongr do continue
        -- `x : UCongr 𝕜 u`, or `x : ∀ j, UCongr 𝕜 (u j)` for one function per lane, with `𝕜` and its instances generic
        let some u := vars.findIdx? fun v => ty.containsFVar v.fvarId! | throwError "{ty} is about no value function"
        let scalars := xs.filter fun y => ty.containsFVar y.fvarId! && !vars.contains y
        let name := (#[body] ++ vals)[u]!.constName!.appendAfter "_congr"
        let id := mkIdent (#[body] ++ vals)[u]!.constName!
        addTheorem name (← mkForallFVars scalars (fill ty)) (← `(tactic| (intros; unfold $id; try split) <;> value_congr))
        old := old.push x
        new := new.push (mkAppN (Lean.mkConst name) scalars)
      let rest := xs.filter (!old.contains ·)
      for x in rest do
        let ty ← inferType x
        if vars[1:].any fun v => ty.containsFVar v.fvarId! then throwError "{ty} would stay a hypothesis on a value function"
      let value := mkAppN (Lean.mkConst tmplName) (xs.map (·.replaceFVars old new))
      let type ← mkForallFVars rest concl
      let value ← mkLambdaFVars rest value
      addDecl (.thmDecl { name := main, levelParams := [], type := type.replaceFVars old new, value := value.replaceFVars old new })
    let axs ← collectAxioms main
    unless axs.all standardAxioms.contains do throwError "{main} uses {axs}"
    logInfo m!"{main} depends on axioms: {axs}"

end Sol.Instance
