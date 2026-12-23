import Sol.AddBody
import Sol.NzDiv
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert

namespace Sol.AddSym
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true)]

/-- decisions by order of the ites that the executor cannot merge -/
partial def trace (ds : List Bool) (pr : PureRegs) : Stmt → Option (PureExecResult × List Bool × List SymTerm)
  | .seq a b => do
    let (o₁, ds1, g1) ← trace ds pr a
    let (o₂, ds2, g2) ← trace ds1 o₁.regs b
    pure (⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩, ds2, g1 ++ g2)
  | .ite c a b =>
    match pureExecStmt block ps pr (.ite c a b) with
    | some r => some (r, ds, [])
    | none => match ds with
      | d :: rest => do
        let (o, ds', gs) ← trace rest pr (if d then a else b)
        pure (o, ds', pr.guard c :: gs)
      | [] => dbgTrace "out of decisions" fun _ => none
  | .instr gi => match pureExecStmt block ps pr (.instr gi) with
    | some r => some ({ r with regs := mapRegs (nzRewrite 28) r.regs }, ds, [])
    | none => dbgTrace s!"FAIL at site {gi.site}" fun _ => none
  | s => match pureExecStmt block ps pr s with
    | some r => some (r, ds, [])
    | none => dbgTrace "FAIL" fun _ => none

def showPath (ds : List Bool) : String :=
  match trace ds initPureRegs0 Sol.AddBf16.body with
  | none => s!"{ds}: none"
  | some (r, rest, gs) => s!"{ds}: writes {r.writes.length} reads {r.reads.length} stv {r.stvBases.length} guards {r.iteGuards.length} exit {r.mayExit} unused {rest.length} decided {gs.length}"

#eval showPath [true]
#eval showPath [false, true]
#eval showPath [false, false]
#eval showPath [false, false, true, true, true, true, true, true, true, true]
#eval showPath [false, false, false, false, false, false, false, false, false, false]
end Sol.AddSym
namespace Sol.AddSym
def instrs : Stmt → List (Nat × String)
  | .instr gi => [(gi.site, toString (repr gi.instr).pretty.length)]
  | .seq a b => instrs a ++ instrs b
  | .ite _ a b => instrs a ++ instrs b
  | .doWhile b _ => instrs b
  | .skip => []
#eval showPath ([false, true] ++ List.replicate 8 false)
#eval showPath ([false, true] ++ List.replicate 8 true)
#eval showPath ([false, true] ++ [false, false, false, true, true, true, true, true])
def vecRes := (trace [false, false, false, false] initPureRegs0 Sol.AddBf16.body).map (·.1)
def vecGuards := (trace [false, false, false, false] initPureRegs0 Sol.AddBf16.body).map (·.2.2)
def tailRes (m : Nat) := (trace ([false, true] ++ List.replicate m false ++ List.replicate (8 - m) true) initPureRegs0 Sol.AddBf16.body).map (·.1)
def tailGuards (m : Nat) := (trace ([false, true] ++ List.replicate m false ++ List.replicate (8 - m) true) initPureRegs0 Sol.AddBf16.body).map (·.2.2)

def fnName (t : SymTerm) : String :=
  match t with
  | .app1 f _ => (toString (repr f).pretty).replace "PtxSem.Symbolic." "" |>.replace "PtxSem.Semantics." ""
  | .app2 f _ _ => (toString (repr f).pretty).replace "PtxSem.Symbolic." "" |>.replace "PtxSem.Semantics." ""
  | .app3 f _ _ _ => (toString (repr f).pretty).replace "PtxSem.Symbolic." "" |>.replace "PtxSem.Semantics." ""
  | _ => ""

/-- DAG printer: returns (table, id) -/
partial def dag (tbl : Array (SymTerm × String)) (t : SymTerm) : Array (SymTerm × String) × Nat :=
  match tbl.findIdx? (fun p => p.1 == t) with
  | some i => (tbl, i)
  | none =>
    let (tbl, desc) := match t with
      | .const z => (tbl, s!"const {z}")
      | .var v => (tbl, (toString (repr v).pretty).replace "PtxSem.Symbolic." "")
      | .app1 _ a => let (tb, ia) := dag tbl a; (tb, s!"{fnName t} n{ia}")
      | .app2 _ a b => let (tb, ia) := dag tbl a; let (tb, ib) := dag tb b; (tb, s!"{fnName t} n{ia} n{ib}")
      | .app3 _ a b c => let (tb, ia) := dag tbl a; let (tb, ib) := dag tb b; let (tb, ic) := dag tb c; (tb, s!"{fnName t} n{ia} n{ib} n{ic}")
      | .unknown => (tbl, "unknown")
    (tbl.push (t, desc), tbl.size)

def showDag (ts : List SymTerm) : String := Id.run do
  let mut tbl : Array (SymTerm × String) := #[]
  let mut roots : List Nat := []
  for t in ts do
    let (tb, i) := dag tbl t
    tbl := tb; roots := roots ++ [i]
  let lines := (List.range tbl.size).map fun i => s!"n{i} := {tbl[i]!.2}"
  return String.intercalate "\n" lines ++ s!"\nroots {roots}"

#eval IO.println (showDag ((vecGuards.getD []) ++ ((vecRes.map fun r => r.writes.map (·.addr) ++ r.writes.map (·.guard) ++ r.stvBases.map (·.addr) ++ r.reads.map (·.addr)).getD [])))
#eval IO.println "----TAIL3"

def rp {α} [Repr α] (x : α) : String := ((repr x).pretty 10000).replace "\n" " "

partial def dagL (tbl : Array (SymTerm × String)) (t : SymTerm) : Array (SymTerm × String) × Nat :=
  match tbl.findIdx? (fun p => p.1 == t) with
  | some i => (tbl, i)
  | none =>
    let (tbl, desc) := match t with
      | .const z => (tbl, s!".const ({z})")
      | .var v => (tbl, s!".var ({rp v})")
      | .app1 f a => let (tb, ia) := dagL tbl a; (tb, s!".app1 ({rp f}) n{ia}")
      | .app2 f a b => let (tb, ia) := dagL tbl a; let (tb, ib) := dagL tb b; (tb, s!".app2 ({rp f}) n{ia} n{ib}")
      | .app3 f a b c => let (tb, ia) := dagL tbl a; let (tb, ib) := dagL tb b; let (tb, ic) := dagL tb c; (tb, s!".app3 ({rp f}) n{ia} n{ib} n{ic}")
      | .unknown => (tbl, ".unknown")
    (tbl.push (t, desc), tbl.size)

instance : Inhabited PureExecResult := ⟨⟨{}, [], [], [], [], false⟩⟩
def exitRes := (trace [true] initPureRegs0 Sol.AddBf16.body).map (·.1)

def recTerms (r : PureExecResult) : List SymTerm :=
  r.writes.flatMap (fun w => [w.guard, w.addr, w.val]) ++ r.reads.flatMap (fun x => [x.guard, x.addr]) ++
    r.stvBases.map (·.addr) ++ r.iteGuards

def intTermsOld : List SymTerm :=
  (vecGuards.getD []) ++ ((vecRes.map fun r => r.writes.map (·.addr) ++ r.writes.map (·.guard) ++ r.stvBases.map (·.addr) ++ r.reads.map (·.addr)).getD []) ++
  ((List.range 8).flatMap fun m => (tailGuards m).getD [] ++ (((tailRes m).map fun r => r.writes.map (·.addr) ++ r.writes.map (·.guard) ++ r.reads.map (·.addr)).getD []))

def intTerms : List SymTerm := intTermsOld ++
  (vecGuards.getD []) ++ ((vecRes.map recTerms).getD []) ++
  ((List.range 8).flatMap fun m => (tailGuards m).getD [] ++ ((tailRes m).map recTerms).getD [])

/-- emit node defs, then per path the records by node names -/
def emit : String := Id.run do
  let mut tbl : Array (SymTerm × String) := #[]
  for t in intTerms do
    let (tb, _) := dagL tbl t
    tbl := tb
  let idOf (t : SymTerm) : String := match tbl.findIdx? (fun p => p.1 == t) with
    | some i => s!"n{i}" | none => "MISSING"
  let lines := (List.range tbl.size).map fun i => s!"def n{i} : SymTerm := {tbl[i]!.2}"
  let recStr (name : String) (r : PureExecResult) : String :=
    let ws := r.writes.map fun w => s!"⟨{idOf w.guard}, {idOf w.addr}, {rp w.width}, {idOf w.val}⟩"
    let rs := r.reads.map fun x => s!"⟨{idOf x.guard}, {idOf x.addr}, {rp x.width}⟩"
    let bs := r.stvBases.map fun b => s!"⟨{idOf b.addr}, {rp b.width}, {b.len}⟩"
    let gs := r.iteGuards.map idOf
    s!"def {name}W : List SymGlobalWrite := [{", ".intercalate ws}]\ndef {name}R : List SymGlobalRead := [{", ".intercalate rs}]\ndef {name}B : List SymStvBase := [{", ".intercalate bs}]\ndef {name}G : List SymTerm := [{", ".intercalate gs}]\ndef {name}X : Bool := {r.mayExit}"
  let mut out := String.intercalate "\n" lines
  out := out ++ "\n" ++ recStr "vec" (vecRes.getD default)
  out := out ++ s!"\n-- vec guards {(vecGuards.getD []).map idOf}"
  for m in List.range 8 do
    out := out ++ "\n" ++ recStr s!"tail{m}" ((tailRes m).getD default)
    out := out ++ s!"\n-- tail{m} guards {((tailGuards m).getD []).map idOf}"
  out := out ++ "\n" ++ recStr "exit" (exitRes.getD default)
  return out

#eval IO.println emit
end Sol.AddSym
