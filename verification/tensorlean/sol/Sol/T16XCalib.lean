import Sol.XClampBF16CSS
import Sol.XAddcmulBF16CSS

/-!
# Build calibration for the 16-bit mixed-stride three-input proofs (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build, all for the bf16 mix with the
first input contiguous and the other two strided: the addcmul kernel against clamp's value functions;
`t16x_clamp_mut_pack.ptx`, the clamp kernel with the first two 32-bit cells of the full-window store
swapped; `t16x_clamp_mut_tail.ptx`, the clamp kernel with the tail's second element stored one element
too far; `t16x_clamp_mut_read.ptx`, the clamp kernel reading the second input's second full-window
element from the third element's address.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.T16XCalib
open Sol.T16XCSS

def bodyPack : Stmt := stmt_of% (include_str "t16x_clamp_mut_pack.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (include_str "t16x_clamp_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyRead : Stmt := stmt_of% (include_str "t16x_clamp_mut_read.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : AddSym.checkRun (runWith Sol.XAddcmulBF16CSS.body vecTbl)
    (N.vecW Sol.XClampBF16CSS.ht) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : AddSym.checkRun (runWith bodyPack vecTbl)
    (N.vecW Sol.XClampBF16CSS.ht) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : AddSym.checkRun (runWith bodyTail (tailTbl 2))
    ((N.tail7W Sol.XClampBF16CSS.ut).take 2) (N.tail7R.take 6) [] [] = true := by
  decide +kernel
theorem calib_read : AddSym.checkRun (runWith bodyRead vecTbl)
    (N.vecW Sol.XClampBF16CSS.ht) N.vecR N.vecB N.vecG = true := by
  decide +kernel

end Sol.T16XCalib
