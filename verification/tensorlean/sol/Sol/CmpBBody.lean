import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The fp32 comparison kernels (eq, ne, lt, le, gt, ge; vector width 4, bool output), second input broadcast along the row, structured from PTX. -/
namespace Sol.CmpBBody
def eq : Stmt := stmt_of% (include_str "cmp_eq_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def ne : Stmt := stmt_of% (include_str "cmp_ne_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def lt : Stmt := stmt_of% (include_str "cmp_lt_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def le : Stmt := stmt_of% (include_str "cmp_le_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def gt : Stmt := stmt_of% (include_str "cmp_gt_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def ge : Stmt := stmt_of% (include_str "cmp_ge_f32_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.CmpBBody
