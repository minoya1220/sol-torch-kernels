import Sol.S3ClampBF16
import Sol.S3AddcmulBF16

/-!
# Build calibration for the 16-bit three-input proofs with all inputs strided (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build: the bf16 addcmul kernel
against clamp's value functions; `t16s_clamp_mut_pack.ptx`, the bf16 clamp kernel with the first
output word's two halves swapped; `t16s_clamp_mut_tail.ptx`, the bf16 clamp kernel with the tail's
second element stored one element too far; `t16s_clamp_mut_third.ptx`, the bf16 clamp kernel with
its third input row read from the second input's pointer.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.T16SCalib
open Sol.T16S

def bodyPack : Stmt := stmt_of% (include_str "t16s_clamp_mut_pack.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (include_str "t16s_clamp_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyThird : Stmt := stmt_of% (include_str "t16s_clamp_mut_third.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : AddSym.checkRun (runWith Sol.S3AddcmulBF16.body vecTbl)
    (N.vecW Sol.S3ClampBF16.ht) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : AddSym.checkRun (runWith bodyPack vecTbl)
    (N.vecW Sol.S3ClampBF16.ht) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : AddSym.checkRun (runWith bodyTail (tailTbl 2))
    ((N.tail7W Sol.S3ClampBF16.ut).take 2) (N.tail7R.take 6) [] [] = true := by
  decide +kernel
theorem calib_third : AddSym.checkRun (runWith bodyThird vecTbl)
    (N.vecW Sol.S3ClampBF16.ht) N.vecR N.vecB N.vecG = true := by
  decide +kernel

end Sol.T16SCalib
