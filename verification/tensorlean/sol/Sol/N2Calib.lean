import Sol.N2Tree
import Sol.Mutate

/-!
# Build calibration for the 128-lane L2 norm proof (fails by design)

Two broken copies of the `norm2` kernel. Each theorem below is a check the proof relies on, run on
the broken kernel; each is false, so this module fails to build. `bodySq` changes one
accumulation step from `fma (x, x, acc)` to `fma (x, 1.0, acc)` (line 263: an element is added, not
its square), so `calib_sq` (the per-lane term matches `specP2` on all 256 threads) is false.
`bodySqrt` replaces the final `sqrt.rn.f32` by a `mov` (line 422), so `calib_sqrt` (the
output's term is `sqrt` of the team's sum) is false.
-/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend Sol.WarpEnv2

namespace Sol.N2Calib

open Sol.N2
open Sol.RowSum (foldC3)

def bodySq : Stmt := stmt_of% (mutate (include_str "red128_norm2.ptx") 263 "%r110, %r108, %r108, %r185" "%r110, %r108, 0f3F800000, %r185") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"
def bodySqrt : Stmt := stmt_of% (mutate (include_str "red128_norm2.ptx") 422 "sqrt.rn.f32" "mov.b32") "kernel_cutlass_inner_kernel_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_cutlasscutecore_Pointerobjectat_Int32_Int32Int32_Int32_Int32Int32__Float32_0"

def stgsOf (b : Stmt) : List Stg := ((recRun initPureRegs0 ⟨[], none⟩ b).map (·.2.stgs)).getD []

def POf (b : Stmt) : SymTerm :=
  match findOwn (.warpValue 338 1 0) (stgsOf b) with | some (_, T) => T | none => .const 0

def DCOf (b : Stmt) : ExecCfg :=
  { packD := true, shfls := shflsOf (stgsOf b), ldsh := ldshOf (stgsOf b), stsh := stshOf (stgsOf b) }

set_option maxRecDepth 100000

set_option maxHeartbeats 0 in
theorem calib_sq : ((List.range 256).all fun j =>
    Sol.AddConc.teq (foldC3 (ceT j) (POf bodySq)) (specP2 j)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem calib_sqrt :
    (match Sol.pathExecD (DCOf bodySqrt) block Sol.N2Probe.ps rmR (decC 0) initPureRegs0 bodySqrt with
    | some r => r.writes.length == 1 && r.writes.all fun w => Sol.AddConc.teq w.val (.app1 fsqrtF (Uk 2))
    | none => false) = true := by decide +kernel

end Sol.N2Calib
