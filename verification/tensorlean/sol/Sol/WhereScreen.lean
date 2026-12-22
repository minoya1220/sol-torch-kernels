import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.NzDiv
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
namespace Sol.WhereScreen
def block : Dim3 := ⟨256, 1, 1⟩
def psB : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w64, true), (32, .w32, true),
   (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true), (52, .w32, true), (56, .w32, true), (60, .w32, true)]
def psU : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w32, true), (20, .w32, true), (24, .w32, true),
   (28, .w32, true), (32, .w32, true), (36, .w32, true)]
partial def trace (ps : List ParamSpec) (nz : Nat) (ds : List Bool) (pr : PureRegs) : Stmt → Except String (PureExecResult × List Bool)
  | .seq a b => do
    let (o₁, ds1) ← trace ps nz ds pr a
    let (o₂, ds2) ← trace ps nz ds1 o₁.regs b
    pure (⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads, o₁.stvBases ++ o₂.stvBases,
      o₁.iteGuards ++ o₂.iteGuards, o₁.mayExit || o₂.mayExit⟩, ds2)
  | .ite c a b =>
    match pureExecStmt block ps pr (.ite c a b) with
    | some r => pure (r, ds)
    | none => match ds with
      | d :: rest => trace ps nz rest pr (if d then a else b)
      | [] => throw "out of decisions"
  | .instr gi => match pureExecStmt block ps pr (.instr gi) with
    | some r => pure ({ r with regs := mapRegs (nzRewrite nz) r.regs }, ds)
    | none => throw s!"FAIL at site {gi.site}"
  | s => match pureExecStmt block ps pr s with
    | some r => pure (r, ds)
    | none => throw "FAIL other"
def screen (name : String) (body : Stmt) (nt : Nat) : String :=
  let ps := psB
  let nz := 36
  let v := match trace ps nz (List.replicate 6 false) initPureRegs0 body with
    | .ok (r, rest) => s!"vec ok w{r.writes.length} r{r.reads.length} rest{rest.length}"
    | .error e => s!"vec {e}"
  let t := match trace ps nz ([false, true] ++ List.replicate nt false) initPureRegs0 body with
    | .ok (r, rest) => s!"tail ok w{r.writes.length} r{r.reads.length} rest{rest.length}"
    | .error e => s!"tail {e}"
  s!"{name}: {v}; {t}"

def w_f32 : Stmt := stmt_of% (include_str "where_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def w_bf16 : Stmt := stmt_of% (include_str "where_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def w_f16 : Stmt := stmt_of% (include_str "where_f16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
#eval IO.println (screen "where f32" w_f32 6)
#eval IO.println (screen "where bf16" w_bf16 12)
#eval IO.println (screen "where f16" w_f16 12)
end Sol.WhereScreen
