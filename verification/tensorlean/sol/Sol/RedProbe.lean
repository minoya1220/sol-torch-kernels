import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.NzDiv
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
/-! Probe of one reduction kernel: the fp32 row sum from the reduction builder (`inner` mode, vector
width 4, a 32-lane team per row, no split, so the launch's grid y is 1). It parses the kernel and runs
TensorLean's pure executor along fixed branch decisions, printing where the executor stops. This is a
diagnostic, not a proof. -/
namespace Sol.RedProbe
def body : Stmt := stmt_of% (include_str "rowsum_f32_tx32.ptx") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec := [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true), (28, .w32, true)]
partial def shape : Stmt → String
  | .skip => "skip" | .instr g => s!"I{g.site}" | .seq a b => s!"{shape a}; {shape b}"
  | .ite _ a b => s!"if({shape a} | {shape b})" | .doWhile b _ => s!"do({shape b})"
#eval (shape body).length
#eval IO.println ((shape body).take 3000)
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
    | some r => some ({ r with regs := mapRegs (nzRewrite 20) r.regs }, ds)
    | none => dbgTrace s!"FAIL at site {gi.site}" fun _ => none
  | .doWhile _ _ => dbgTrace "doWhile reached" fun _ => none
  | s => match pureExecStmt block ps pr s with
    | some r => some (r, ds)
    | none => dbgTrace "FAIL other" fun _ => none
#eval (trace [false,false,false,false,false,false,false,false] initPureRegs0 body).isSome
#eval (trace [true,true,true,true,true,true,true,true] initPureRegs0 body).isSome
#eval (trace [false,true,true,true,true,true,true,true] initPureRegs0 body).isSome
end Sol.RedProbe
