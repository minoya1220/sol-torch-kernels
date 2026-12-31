import Sol.N1Tree
import Sol.Mutate

/-!
# Build calibration for the 128-lane L1 norm proof (fails by design)

Two broken copies of the `norm1` kernel. Each theorem below is a check the proof relies on, run on
the broken kernel; each is false, so this module fails to build. `bodyAbs` drops one
element's `abs` (line 267, `abs.f32` replaced by `mov.b32`), so `calib_abs` (the per-lane term
matches `specP2` on all 256 threads) is false. `bodyComb` drops the `abs` of the partner's
value in the last combine after the barrier (line 439), so `calib_comb` (the output's term is the
team's value) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.N1Calib

open Sol.N1
open Sol.RowSum (foldC3)

def bodyAbs : Stmt := stmt_of% (mutate (include_str "red128_norm1.ptx") 267 "abs.f32" "mov.b32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodyComb : Stmt := stmt_of% (mutate (include_str "red128_norm1.ptx") 439 "abs.f32" "mov.b32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], none⟩ b).map (·.2.stgs)).getD []

def POf (b : Stmt) : SymTerm :=
  match findOwn (.warpValue 353 1 0) (stgsOf b) with | some (_, T) => T | none => .const 0

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

def outOk (b : Stmt) : Bool :=
  match Sol.pathExecD (DCOf b) block Sol.N1Probe.ps rmR (decC 0) initPureRegs0 b with
  | some r => r.writes.length == 1 && r.writes.all fun w => Sol.AddConc.teq w.val (Uk 2)
  | none => false

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_abs : ((List.range 256).all fun j =>
    Sol.AddConc.teq (foldC3 (ceT j) (POf bodyAbs)) (specP2 j)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_comb : outOk bodyComb = true := by decide +kernel

end Sol.N1Calib
