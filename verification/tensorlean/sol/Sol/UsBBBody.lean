import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend
namespace Sol.UsBBBody
def add : Stmt := stmt_of% (include_str "add_bf16_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.UsBBBody
