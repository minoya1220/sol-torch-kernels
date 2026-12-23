import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 and fp16 three-input kernels clamp and addcmul (vector width 8, all three inputs with any
row stride), structured from PTX. -/
namespace Sol.T16SBody
def clamp : Stmt := stmt_of% (include_str "clamp_bf16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def addcmul : Stmt := stmt_of% (include_str "addcmul_bf16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clampF16 : Stmt := stmt_of% (include_str "clamp_f16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def addcmulF16 : Stmt := stmt_of% (include_str "addcmul_f16_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
end Sol.T16SBody
