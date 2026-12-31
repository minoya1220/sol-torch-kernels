import Sol.EwAddF32
import Sol.EwMaximumF32
import Sol.EwMinimumF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof: the per-kernel checks it rests on must fail on
deliberately wrong builds (vector lanes swapped, window stride halved, tail reading one input twice)
and on a kernel paired with the wrong operation. Every `theorem` below must fail to build. -/
namespace Sol.F32Calib
open Sol.F32 Sol.F32.N

def mutLane : Stmt := stmt_of% (mutate (include_str "add_f32.ptx") 120 "[%rd33], {%r47, %r48, %r51, %r52}" "[%rd33], {%r48, %r47, %r51, %r52}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutWindow : Stmt := stmt_of% (mutate (include_str "add_f32.ptx") 66 "%r24, %r23, 2" "%r24, %r23, 1") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutTail : Stmt := stmt_of% (mutate (include_str "add_f32.ptx") 132 "%r27, %r25, %r26" "%r27, %r25, %r25") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval (kernel Sol.EwAddF32.ut).runs Sol.EwAddF32.body (kernel Sol.EwAddF32.ut).vec
#eval (kernel Sol.EwAddF32.ut).runs mutLane (kernel Sol.EwAddF32.ut).vec
#eval (kernel Sol.EwAddF32.ut).runs mutWindow (kernel Sol.EwAddF32.ut).vec
#eval (kernel Sol.EwAddF32.ut).runs mutTail ((kernel Sol.EwAddF32.ut).tailP 1)
#eval (kernel Sol.EwMinimumF32.ut).runs Sol.EwMaximumF32.body (kernel Sol.EwMinimumF32.ut).vec

set_option maxRecDepth 100000 in
theorem lane_vec : (kernel Sol.EwAddF32.ut).runs mutLane (kernel Sol.EwAddF32.ut).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : (kernel Sol.EwAddF32.ut).runs mutWindow (kernel Sol.EwAddF32.ut).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : (kernel Sol.EwAddF32.ut).runs mutTail ((kernel Sol.EwAddF32.ut).tailP 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem max_as_min : (kernel Sol.EwMinimumF32.ut).runs Sol.EwMaximumF32.body (kernel Sol.EwMinimumF32.ut).vec = true := by
  decide
end Sol.F32Calib
