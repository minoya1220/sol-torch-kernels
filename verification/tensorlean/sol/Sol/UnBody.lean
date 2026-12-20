import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 neg and abs elementwise kernels (vector width 8, one input), structured from PTX. -/
namespace Sol.UnBody
def neg : Stmt := stmt_of% (include_str "neg_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
def abs : Stmt := stmt_of% (include_str "abs_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
end Sol.UnBody
