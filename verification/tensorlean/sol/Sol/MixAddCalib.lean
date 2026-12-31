import Sol.TernAddcdivBF16
import Sol.TernLerpBF16
import Sol.Mutate

/-!
# Build calibration for the fork's mixed-precision add and sub (fails by design)

Three checks of `PathsOk` that are false, so this module fails to build, all on the contiguous 16-bit
three-input template: `bodySub`, the bf16 addcdiv kernel with its first full-window
`add.rn.f32.bf16` made a `sub.rn.f32.bf16`; `bodyAdd`, the bf16 lerp kernel with its first
full-window `sub.rn.f32.bf16` made an `add.rn.f32.bf16`; and the bf16 lerp kernel checked against
addcdiv's value functions. Each wrong build is checked against the real kernel's value functions.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.MixAddCalib
open Sol.T16

def bodySub : Stmt := stmt_of% (mutate (include_str "addcdiv_bf16.ptx") 162 "add.rn.f32.bf16" "sub.rn.f32.bf16") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyAdd : Stmt := stmt_of% (mutate (include_str "lerp_bf16.ptx") 161 "sub.rn.f32.bf16" "add.rn.f32.bf16") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_sub : (kernel Sol.TernAddcdivBF16.ut Sol.TernAddcdivBF16.vt).runs bodySub (kernel Sol.TernAddcdivBF16.ut Sol.TernAddcdivBF16.vt).vec = true := by
  decide +kernel
theorem calib_add : (kernel Sol.TernLerpBF16.ut Sol.TernLerpBF16.vt).runs bodyAdd (kernel Sol.TernLerpBF16.ut Sol.TernLerpBF16.vt).vec = true := by
  decide +kernel
theorem calib_op : (kernel Sol.TernAddcdivBF16.ut Sol.TernAddcdivBF16.vt).runs Sol.TernLerpBF16.body (kernel Sol.TernAddcdivBF16.ut Sol.TernAddcdivBF16.vt).vec = true := by
  decide +kernel

end Sol.MixAddCalib
