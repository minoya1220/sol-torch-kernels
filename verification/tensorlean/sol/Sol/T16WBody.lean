import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 and fp16 `where` elementwise kernels (a bool condition and two 16-bit inputs, vector width
8), structured from PTX by the TensorLean fork's frontend. -/
namespace Sol.T16WBody
def whrB : Stmt := stmt_of% (include_str "where_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def whrH : Stmt := stmt_of% (include_str "where_f16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
end Sol.T16WBody
