import Sol.S3LLerpF32
import Sol.Mutate

/-!
# Build calibration for the fp32 lerp proof with all inputs strided (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build: the full windows checked against
the tail's value function (the reason the one-value-function template could not take this kernel);
`bodyPack`, the kernel with the first two elements of the full-window store swapped;
`bodyTail`, the kernel with the tail's second element stored one element too far;
`bodyRead`, the kernel reading the second input's second full-window element from the
third element's address.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.S3LCalib
open Sol.F32S3L

def bodyPack : Stmt := stmt_of% (mutate (include_str "lerp_f32_sss.ptx") 166 "[%rd102], {%r89, %r96, %r103, %r110}" "[%rd102], {%r96, %r89, %r103, %r110}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "lerp_f32_sss.ptx") 230 "[%rd7+4], %r47" "[%rd7+8], %r47") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyRead : Stmt := stmt_of% (mutate (include_str "lerp_f32_sss.ptx") 112 "%r75, [%rd88]" "%r75, [%rd89]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000

theorem calib_one_value : Sol.F32.checkRun (runWith Sol.S3LLerpF32.body vecTbl)
    (Sol.F32S3.N.vecW Sol.S3LLerpF32.bt) Sol.F32S3.N.vecR Sol.F32S3.N.vecB Sol.F32S3.N.vecG = true := by
  decide
theorem calib_pack : Sol.F32.checkRun (runWith bodyPack vecTbl)
    (Sol.F32S3.N.vecW Sol.S3LLerpF32.vt) Sol.F32S3.N.vecR Sol.F32S3.N.vecB Sol.F32S3.N.vecG = true := by
  decide
theorem calib_tail : Sol.F32.checkRun (runWith bodyTail (tailTbl 2))
    ((Sol.F32S3.N.tailW Sol.S3LLerpF32.bt).take 2) (Sol.F32S3.N.tailR.take 6) [] [] = true := by
  decide
theorem calib_read : Sol.F32.checkRun (runWith bodyRead vecTbl)
    (Sol.F32S3.N.vecW Sol.S3LLerpF32.vt) Sol.F32S3.N.vecR Sol.F32S3.N.vecB Sol.F32S3.N.vecG = true := by
  decide

end Sol.S3LCalib
