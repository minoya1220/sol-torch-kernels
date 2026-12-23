import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 `where` elementwise kernel (a bool condition and two fp32 inputs, vector width 4),
structured from PTX by the TensorLean fork's frontend. -/
namespace Sol.F32WBody
def whr : Stmt := stmt_of% (include_str "where_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
end Sol.F32WBody
