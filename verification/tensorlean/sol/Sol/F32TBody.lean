import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 addcmul elementwise kernel (three inputs, vector width 4), structured from PTX. -/
namespace Sol.F32TBody
def addcmul : Stmt := stmt_of% (include_str "addcmul_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
end Sol.F32TBody
