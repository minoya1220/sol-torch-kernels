import Sol.VMTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row variance-and-mean proof (fails by design)

Three broken copies of the `var_mean` kernel. Each theorem below is a check the proof relies on, run
on the broken kernel; each is false, so this module fails to build. `bodyUpd` multiplies
instead of dividing in one Welford update (line 186) and `bodySum` subtracts an element from
the plain sum instead of adding it (line 190), so `calib_upd` and `calib_sum` (the per-lane states
match `specP` on all 256 threads) are false. `bodyRcp` drops the mean's reciprocal (line
409, `rcp.rn.f32` becomes `mov.b32`), so `calib_rcp` (the mean output's term) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.VMCalib

open Sol.VM Sol.VMTpl
open Sol.RowSum (foldC3)

def bodyUpd : Stmt := stmt_of% (mutate (include_str "red128_var_mean.ptx") 186 "div.rn.f32" "mul.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutla_0"
def bodySum : Stmt := stmt_of% (mutate (include_str "red128_var_mean.ptx") 190 "add.f32" "sub.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutla_0"
def bodyRcp : Stmt := stmt_of% (mutate (include_str "red128_var_mean.ptx") 409 "rcp.rn.f32" "mov.b32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutla_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], []⟩ b).map (·.2.stgs)).getD []

def ownOf (b : Stmt) (x : Nat) : SymTerm :=
  match findOwn (.warpValue x 1 0) (stgsOf b) with | some (_, T) => T | none => .unknown

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

def meanOk (b : Stmt) : Bool :=
  match Sol.pathExecL 4 (DCOf b) block Sol.VMProbe.ps rmR (decC 0) initPureRegs0 b with
  | some r => match r.writes with
    | [_, w] => symTermEq w.val (Sol.fill (fun i =>
        if i < 4 then ownOf b (341 + i) else if i < 8 then vars 341 (i - 4) else .unknown) outM)
    | _ => false
  | none => false

def specOk (b : Stmt) : Bool := (List.range 256).all fun j => (List.range 4).all fun k =>
  Sol.AddConc.teq (foldC3 (ceT j) (ownOf b (231 + k))) (specP j k)

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_upd : specOk bodyUpd = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_sum : specOk bodySum = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_rcp : meanOk bodyRcp = true := by decide +kernel

end Sol.VMCalib
