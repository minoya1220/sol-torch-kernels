import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend
namespace Sol.F32SSBody
def add : Stmt := stmt_of% (include_str "add_f32_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.F32SSBody
