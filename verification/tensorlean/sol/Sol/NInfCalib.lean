import Sol.NInfTree
import Sol.Mutate

/-!
# Build calibration for the 128-lane infinity norm proof (fails by design)

Two broken copies of the `norm_inf` kernel. Each theorem below is a check the proof relies on, run on
the broken kernel; each is false, so this module fails to build. `bodyCmp` drops one
element's `abs.f32` (line 164, replaced by `mov.b32`), so `calib_cmp` (the per-lane term matches `specP2` on all 256 threads) is false. `bodyNan`
changes the NaN test of the last combine after the barrier from `setp.nan.f32` to `setp.num.f32`
(line 272), so `calib_nan` (the output's term is the team's value) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.NInfCalib

open Sol.NInf
open Sol.RowSum (foldC3)

def bodyCmp : Stmt := stmt_of% (mutate (include_str "red128_norm_inf.ptx") 164 "abs.f32" "mov.b32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodyNan : Stmt := stmt_of% (mutate (include_str "red128_norm_inf.ptx") 272 "setp.nan.f32" "setp.num.f32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], none⟩ b).map (·.2.stgs)).getD []

def POf (b : Stmt) : SymTerm :=
  match findOwn (.warpValue 183 1 0) (stgsOf b) with | some (_, T) => T | none => .const 0

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

def outOk (b : Stmt) : Bool :=
  match Sol.pathExecL 4 (DCOf b) block Sol.NInfProbe.ps rmR (decC 0) initPureRegs0 b with
  | some r => r.writes.length == 1 && r.writes.all fun w => Sol.AddConc.teq w.val (Uk 2)
  | none => false

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_cmp : ((List.range 256).all fun j =>
    Sol.AddConc.teq (foldC3 (ceT j) (POf bodyCmp)) (specP2 j)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_nan : outOk bodyNan = true := by decide +kernel

end Sol.NInfCalib
