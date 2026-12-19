import Reconstruct.StmtElab
open PtxSem.Semantics PtxSem.Symbolic

/-! The two deliberately wrong builds of the add kernel, used only for calibration. -/
namespace Sol.AddMut
def mutLane : Stmt := stmt_of% (include_str "add_bf16_mut_lane.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutWindow : Stmt := stmt_of% (include_str "add_bf16_mut_window.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.AddMut
