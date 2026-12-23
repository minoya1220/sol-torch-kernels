import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend
namespace Sol.F32QBody
def neg : Stmt := stmt_of% (include_str "neg_f32_o2.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32_Int32_0"
end Sol.F32QBody
