import Sol.ANTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane row `any` proof (fails by design)

Two broken copies of the `any` kernel. Each theorem below is a check the proof relies on, run on the
broken kernel; each is false, so this module fails to build. `bodyNe` tests one element with
`setp.eq` instead of `setp.neu` (line 345), so `calib_ne` (the per-lane values match `specP` on
all 256 threads) is false. `bodyRnd` converts the result with `cvt.rni` instead of
`cvt.rzi` (line 464), so `calib_rnd` (the output's term) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.ANCalib

open Sol.AN Sol.VarTpl
open Sol.RowSum (foldC3)

def bodyNe : Stmt := stmt_of% (mutate (include_str "red128_any.ptx") 345 "setp.neu.f32" "setp.eq.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodyRnd : Stmt := stmt_of% (mutate (include_str "red128_any.ptx") 464 "cvt.rzi.u16.f32" "cvt.rni.u16.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], []⟩ b).map (·.2.stgs)).getD []

def ownOf (b : Stmt) (x : Nat) : SymTerm :=
  match findOwn (.warpValue x 1 0) (stgsOf b) with | some (_, T) => T | none => .unknown

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

def outOk (b : Stmt) : Bool :=
  match Sol.pathExecL 4 (DCOf b) block Sol.ANProbe.ps rmR (decC 0) initPureRegs0 b with
  | some r => match r.writes with
    | [w] => symTermEq w.val (.app1 trunc8Fn (.app1 cvtF (Sol.fill (fun i =>
        if i < 1 then ownOf b (401 + i) else if i < 2 then vars 401 (i - 1) else .unknown) (mx1 0))))
    | _ => false
  | none => false

def specOk (b : Stmt) : Bool := (List.range 256).all fun j =>
  Sol.AddConc.teq (foldC3 (ceT j) (ownOf b 359)) (specP j 0)

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_ne : specOk bodyNe = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_rnd : outOk bodyRnd = true := by decide +kernel

end Sol.ANCalib
