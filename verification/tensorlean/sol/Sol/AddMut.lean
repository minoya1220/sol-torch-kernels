import Reconstruct.StmtElab
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic

/-! The two deliberately wrong builds of the add kernel, used only for calibration. -/
namespace Sol.AddMut
def mutLane : Stmt := stmt_of% (mutate (include_str "add_bf16.ptx") 135 "%rs60, %rs3, %rs58" "%rs60, %rs4, %rs58") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutWindow : Stmt := stmt_of% (mutate (include_str "add_bf16.ptx") 67 "%r20, %r19, 3" "%r20, %r19, 2") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
end Sol.AddMut
