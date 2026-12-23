import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.NzDiv
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
namespace Sol.CmpScreen
def block : Dim3 := ⟨256, 1, 1⟩
def psB : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true)]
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
def screen (name : String) (bin : Bool) (body : Stmt) : String :=
  let ps := if bin then psB else psU
  let nz := if bin then 28 else 20
  let nv := if bin then 4 else 3
  let v := match trace ps nz (List.replicate nv false) initPureRegs0 body with
    | .ok (r, rest) => s!"vec ok w{r.writes.length} r{r.reads.length} rest{rest.length}"
    | .error e => s!"vec {e}"
  let t := match trace ps nz ([false, true] ++ List.replicate 4 false) initPureRegs0 body with
    | .ok (r, rest) => s!"tail4 ok w{r.writes.length} r{r.reads.length} rest{rest.length}"
    | .error e => s!"tail4 {e}"
  s!"{name}: {v}; {t}"

def c_f32 : Stmt := stmt_of% (include_str "eq_f32b.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
#eval IO.println (screen "eq f32" true c_f32)
def c_bf16 : Stmt := stmt_of% (include_str "eq_bf16b.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
#eval IO.println (screen "eq bf16 (vec decisions may differ)" true c_bf16)
end Sol.CmpScreen
