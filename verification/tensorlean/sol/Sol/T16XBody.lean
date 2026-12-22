import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 three-input kernels with some inputs contiguous along the row and the others strided, structured
from PTX (`c` contiguous, `s` strided, in input order). -/
namespace Sol.T16XBody
def clamp_ccs : Stmt := stmt_of% (include_str "clamp_bf16_ccs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clamp_csc : Stmt := stmt_of% (include_str "clamp_bf16_csc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clamp_scc : Stmt := stmt_of% (include_str "clamp_bf16_scc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clamp_css : Stmt := stmt_of% (include_str "clamp_bf16_css.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clamp_scs : Stmt := stmt_of% (include_str "clamp_bf16_scs.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clamp_ssc : Stmt := stmt_of% (include_str "clamp_bf16_ssc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
end Sol.T16XBody
