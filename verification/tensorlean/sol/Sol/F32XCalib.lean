import Sol.XClampF32CSS
import Sol.XAddcmulF32CSS
import Sol.Mutate

/-!
# Build calibration for the fp32 mixed-stride three-input proofs (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build, all for the mix with the first
input contiguous and the other two strided: the addcmul kernel against clamp's value functions;
`bodyPack`, the clamp kernel with the first two elements of the full-window store
swapped; `bodyTail`, the clamp kernel with the tail's second element stored one element
too far; `bodyRead`, the clamp kernel reading the second strided element of the second
input from the third element's address.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.F32XCalib
open Sol.F32XCSS

def bodyPack : Stmt := stmt_of% (mutate (include_str "clamp_f32_css.ptx") 167 "[%rd81], {%r70, %r74, %r80, %r84}" "[%rd81], {%r74, %r70, %r80, %r84}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "clamp_f32_css.ptx") 222 "[%rd9+4], %r38" "[%rd9+8], %r38") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyRead : Stmt := stmt_of% (mutate (include_str "clamp_f32_css.ptx") 113 "%r58, [%rd68]" "%r58, [%rd69]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).runs Sol.XAddcmulF32CSS.body (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).vec = true := by
  decide +kernel
theorem calib_pack : (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).runs bodyPack (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).vec = true := by
  decide +kernel
theorem calib_tail : (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).runs bodyTail ((kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).tailP 2) = true := by
  decide +kernel
theorem calib_read : (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).runs bodyRead (kernel Sol.XClampF32CSS.bt Sol.XClampF32CSS.vt).vec = true := by
  decide +kernel

end Sol.F32XCalib
