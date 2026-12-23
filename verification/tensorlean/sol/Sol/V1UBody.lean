import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend
namespace Sol.V1UBody
def neg : Stmt := stmt_of% (include_str "neg_f32_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
end Sol.V1UBody
