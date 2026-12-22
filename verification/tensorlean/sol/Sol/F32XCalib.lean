import Sol.XClampF32CSS
import Sol.XAddcmulF32CSS

/-!
# Build calibration for the fp32 mixed-stride three-input proofs (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build, all for the mix with the first
input contiguous and the other two strided: the addcmul kernel against clamp's value functions;
`f32x_clamp_mut_pack.ptx`, the clamp kernel with the first two elements of the full-window store
swapped; `f32x_clamp_mut_tail.ptx`, the clamp kernel with the tail's second element stored one element
too far; `f32x_clamp_mut_read.ptx`, the clamp kernel reading the second strided element of the second
input from the third element's address.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.F32XCalib
open Sol.F32XCSS

def bodyPack : Stmt := stmt_of% (include_str "f32x_clamp_mut_pack.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (include_str "f32x_clamp_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyRead : Stmt := stmt_of% (include_str "f32x_clamp_mut_read.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : F32.checkRun (runWith Sol.XAddcmulF32CSS.body vecTbl)
    (N.vecW Sol.XClampF32CSS.vt) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : F32.checkRun (runWith bodyPack vecTbl)
    (N.vecW Sol.XClampF32CSS.vt) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : F32.checkRun (runWith bodyTail (tailTbl 2))
    ((N.tailW Sol.XClampF32CSS.bt).take 2) (N.tailR.take 6) [] [] = true := by
  decide +kernel
theorem calib_read : F32.checkRun (runWith bodyRead vecTbl)
    (N.vecW Sol.XClampF32CSS.vt) N.vecR N.vecB N.vecG = true := by
  decide +kernel

end Sol.F32XCalib
