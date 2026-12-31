import Sol.XClampBF16CSS
import Sol.XAddcmulBF16CSS
import Sol.Mutate

/-!
# Build calibration for the 16-bit mixed-stride three-input proofs (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build, all for the bf16 mix with the
first input contiguous and the other two strided: the addcmul kernel against clamp's value functions;
`bodyPack`, the clamp kernel with the first two 32-bit cells of the full-window store
swapped; `bodyTail`, the clamp kernel with the tail's second element stored one element
too far; `bodyRead`, the clamp kernel reading the second input's second full-window
element from the third element's address.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.T16XCalib
open Sol.T16XCSS

def bodyPack : Stmt := stmt_of% (mutate (include_str "clamp_bf16_css.ptx") 229 "[%rd126], {%r25, %r26, %r27, %r28}" "[%rd126], {%r26, %r25, %r27, %r28}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "clamp_bf16_css.ptx") 284 "[%rd9+2], %rs14" "[%rd9+4], %rs14") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyRead : Stmt := stmt_of% (mutate (include_str "clamp_bf16_css.ptx") 121 "%rs66, [%rd105]" "%rs66, [%rd106]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).runs Sol.XAddcmulBF16CSS.body (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).vec = true := by
  decide +kernel
theorem calib_pack : (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).runs bodyPack (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).vec = true := by
  decide +kernel
theorem calib_tail : (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).runs bodyTail ((kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).tailP 2) = true := by
  decide +kernel
theorem calib_read : (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).runs bodyRead (kernel Sol.XClampBF16CSS.ut Sol.XClampBF16CSS.ht).vec = true := by
  decide +kernel

end Sol.T16XCalib
