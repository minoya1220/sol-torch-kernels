import Sol.RedProbe
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! Diagnostic for the row sum's window loop (proves nothing). Run from unknown registers, the
executor stops at the loop body's first instruction (site 156), which reads a loop-carried counter
set before the loop. With the grid-y divisor rewritten (`nctaid.y << 5` to `posTerm32` of itself,
which keeps its value for grid y in [1, 2^26) and which TensorLean's executor with this PR's
`divSafe` patch accepts as a nonzero divisor), 5 of the 64 branch patterns tried reach the loop; on
each, the body's straight-line start runs, and the executor then stops in the element-by-element
branch of the window's range check, at site 183 (PTX line 222, `mov.b64 %rd40, {%r93, %r94}`), which
packs a word just loaded from global memory into half of a 64-bit register: the construct of item 3
of "Reduction attempt". -/
namespace Sol.LoopProbe
open Sol.RedProbe
partial def loops : Stmt → List (Stmt × Guard)
  | .seq a b => loops a ++ loops b
  | .ite _ a b => loops a ++ loops b
  | .doWhile b c => (b, c) :: loops b
  | _ => []
#eval (loops body).length
partial def runEach (pr : PureRegs) : Stmt → Option PureRegs
  | .seq a b => do let p ← runEach pr a; runEach p b
  | s => match pureExecStmt block ps pr s with
    | some r => some r.regs
    | none => match s with
      | .instr gi => dbgTrace s!"FAIL at site {gi.site}" fun _ => none
      | .ite _ _ _ => dbgTrace "FAIL at ite" fun _ => none
      | _ => dbgTrace "FAIL other" fun _ => none
#eval (loops body).map fun (b, _) => (shape b).take 200
#eval (loops body).map fun (b, _) => (pureExecStmt block ps initPureRegs0 b).isSome
#eval (loops body).map fun (b, _) => (runEach initPureRegs0 b).isSome
#eval (loops body).map fun (b, _) => match pureExecStmt block ps initPureRegs0 b with
  | some r => (r.writes.length, r.reads.length, r.mayExit, r.iteGuards.length, r.regs.entries.length)
  | none => (0, 0, true, 0, 0)
end Sol.LoopProbe
namespace Sol.LoopProbe
open Sol.RedProbe
partial def firstInstr : Stmt → Option GInstr
  | .instr g => some g | .seq a b => (firstInstr a).orElse fun _ => firstInstr b
  | .ite _ a b => (firstInstr a).orElse fun _ => firstInstr b | .doWhile b _ => firstInstr b | _ => none
#eval match (loops body).head? with
  | some (b, _) => match firstInstr b with | some g => s!"{g.site}" | none => "none"
  | none => "no loop"
#eval match (loops body).head? with
  | some (b, _) => match firstInstr b with
    | some g => toString (pureStepInstr block ps initPureRegs0 g.instr).isSome ++ " ok"
    | none => "none"
  | none => "no loop"
end Sol.LoopProbe
namespace Sol.LoopProbe
open Sol.RedProbe
def shlRewrite : SymTerm → SymTerm
  | t@(.app2 (.shl _) (.var (.sreg .nctaidY)) (.const 5)) => Sol.posTerm32 t
  | t => Sol.nzRewrite 20 t
partial def trace (ds : List Bool) (pr : PureRegs) : Stmt → Option (PureExecResult × List Bool)
  | .seq a b => do
    let (o₁, ds1) ← trace ds pr a
    let (o₂, ds2) ← trace ds1 o₁.regs b
    pure (⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩, ds2)
  | .ite c a b =>
    match pureExecStmt block ps pr (.ite c a b) with
    | some r => some (r, ds)
    | none => match ds with
      | d :: rest => trace rest pr (if d then a else b)
      | [] => dbgTrace "out of decisions" fun _ => none
  | .instr gi => match pureExecStmt block ps pr (.instr gi) with
    | some r => some ({ r with regs := mapRegs shlRewrite r.regs }, ds)
    | none => dbgTrace s!"FAIL at site {gi.site}" fun _ => none
  | .doWhile _ _ => dbgTrace s!"doWhile reached, decisions left {ds.length}" fun _ => none
  | s => match pureExecStmt block ps pr s with
    | some r => some (r, ds)
    | none => dbgTrace "FAIL other" fun _ => none
def allDs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allDs n).flatMap fun l => [false :: l, true :: l]
#eval ((allDs 6).map fun ds => (trace (ds ++ List.replicate 10 false) initPureRegs0 body).isSome).length
end Sol.LoopProbe
namespace Sol.LoopProbe
open Sol.RedProbe
/-- As `trace`, but stops at the first loop and returns the registers there with the loop. -/
partial def toLoop (ds : List Bool) (pr : PureRegs) : Stmt → Except (PureRegs × Stmt × Guard) (Option (PureRegs × List Bool))
  | .seq a b => do
    match ← toLoop ds pr a with
    | some (p, ds1) => toLoop ds1 p b
    | none => pure none
  | .ite c a b =>
    match pureExecStmt block ps pr (.ite c a b) with
    | some r => pure (some (r.regs, ds))
    | none => match ds with
      | d :: rest => toLoop rest pr (if d then a else b)
      | [] => pure none
  | .instr gi => match pureExecStmt block ps pr (.instr gi) with
    | some r => pure (some (mapRegs shlRewrite r.regs, ds))
    | none => pure none
  | .doWhile b c => throw (pr, b, c)
  | s => match pureExecStmt block ps pr s with
    | some r => pure (some (r.regs, ds))
    | none => pure none
def loopEntries : List (List Bool × PureRegs × Stmt × Guard) :=
  (allDs 6).filterMap fun ds => match toLoop (ds ++ List.replicate 10 false) initPureRegs0 body with
    | .error (p, b, c) => some (ds, p, b, c) | .ok _ => none
#eval loopEntries.length
#eval loopEntries.map fun (ds, p, b, _) => (ds, (pureExecStmt block ps p b).isSome, (runEach p b).isSome)
end Sol.LoopProbe
