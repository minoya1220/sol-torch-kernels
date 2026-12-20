import Reconstruct.StmtElab
import Reconstruct.PureCert
import Sol.NzDiv
import Sol.PathExec
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert Frontend
namespace Sol.F32Screen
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
def b_fmod : Stmt := stmt_of% (include_str "fmod_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
#eval IO.println (screen "fmod" true b_fmod)
def b_remainder : Stmt := stmt_of% (include_str "remainder_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
#eval IO.println (screen "remainder" true b_remainder)
def b_pow : Stmt := stmt_of% (include_str "pow_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
#eval IO.println (screen "pow" true b_pow)
def b_atan2 : Stmt := stmt_of% (include_str "atan2_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
#eval IO.println (screen "atan2" true b_atan2)
def u_elu : Stmt := stmt_of% (include_str "elu_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "elu" false u_elu)
def u_sigmoid : Stmt := stmt_of% (include_str "sigmoid_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "sigmoid" false u_sigmoid)
def u_silu : Stmt := stmt_of% (include_str "silu_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "silu" false u_silu)
def u_gelu : Stmt := stmt_of% (include_str "gelu_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "gelu" false u_gelu)
def u_gelu_tanh : Stmt := stmt_of% (include_str "gelu_tanh_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "gelu_tanh" false u_gelu_tanh)
def u_softplus : Stmt := stmt_of% (include_str "softplus_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "softplus" false u_softplus)
def u_mish : Stmt := stmt_of% (include_str "mish_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "mish" false u_mish)
def u_exp : Stmt := stmt_of% (include_str "exp_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "exp" false u_exp)
def u_expm1 : Stmt := stmt_of% (include_str "expm1_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "expm1" false u_expm1)
def u_log : Stmt := stmt_of% (include_str "log_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "log" false u_log)
def u_log2 : Stmt := stmt_of% (include_str "log2_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "log2" false u_log2)
def u_log10 : Stmt := stmt_of% (include_str "log10_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "log10" false u_log10)
def u_log1p : Stmt := stmt_of% (include_str "log1p_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "log1p" false u_log1p)
def u_sin : Stmt := stmt_of% (include_str "sin_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "sin" false u_sin)
def u_cos : Stmt := stmt_of% (include_str "cos_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "cos" false u_cos)
def u_tan : Stmt := stmt_of% (include_str "tan_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "tan" false u_tan)
def u_tanh : Stmt := stmt_of% (include_str "tanh_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "tanh" false u_tanh)
def u_erf : Stmt := stmt_of% (include_str "erf_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "erf" false u_erf)
def u_erfc : Stmt := stmt_of% (include_str "erfc_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
#eval IO.println (screen "erfc" false u_erfc)
end Sol.F32Screen
