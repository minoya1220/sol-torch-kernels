import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 add kernel with its second input broadcast along the row (row stride 0), vector width 4,
structured from PTX. -/
namespace Sol.F32BBody
def add : Stmt := stmt_of% (include_str "add_f32_bcb.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.F32BBody
