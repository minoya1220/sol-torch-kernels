import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 add and neg elementwise kernels (vector width 4), structured from PTX. -/
namespace Sol.F32Body
def add : Stmt := stmt_of% (include_str "add_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def neg : Stmt := stmt_of% (include_str "neg_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
end Sol.F32Body
