import Reconstruct.StmtElab
import Reconstruct.PureCert
open PtxSem.Semantics Frontend

/-! The bf16 and fp16 comparison kernels (eq, ne, lt, le, gt, ge; vector width 8, bool output), second input broadcast along the row,
structured from PTX. -/
namespace Sol.Cmp16BBody
def eq : Stmt := stmt_of% (include_str "cmp_eq_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def ne : Stmt := stmt_of% (include_str "cmp_ne_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def lt : Stmt := stmt_of% (include_str "cmp_lt_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def le : Stmt := stmt_of% (include_str "cmp_le_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def gt : Stmt := stmt_of% (include_str "cmp_gt_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def ge : Stmt := stmt_of% (include_str "cmp_ge_bf16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def eqF16 : Stmt := stmt_of% (include_str "cmp_eq_f16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def neF16 : Stmt := stmt_of% (include_str "cmp_ne_f16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def ltF16 : Stmt := stmt_of% (include_str "cmp_lt_f16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def leF16 : Stmt := stmt_of% (include_str "cmp_le_f16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def gtF16 : Stmt := stmt_of% (include_str "cmp_gt_f16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def geF16 : Stmt := stmt_of% (include_str "cmp_ge_f16_bc10.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.Cmp16BBody
