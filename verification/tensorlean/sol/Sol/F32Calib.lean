import Sol.EwAddF32
import Sol.EwMaximumF32
import Sol.EwMinimumF32
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof: the per-kernel checks it rests on must fail on
deliberately wrong builds (vector lanes swapped, window stride halved, tail reading one input twice)
and on a kernel paired with the wrong operation. Every `theorem` below must fail to build. -/
namespace Sol.F32Calib
open Sol.F32 Sol.F32.N

def mutLane : Stmt := stmt_of% (include_str "add_f32_mut_lane.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutWindow : Stmt := stmt_of% (include_str "add_f32_mut_window.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutTail : Stmt := stmt_of% (include_str "add_f32_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval checkRun (runWith Sol.EwAddF32.body vecTbl) (vecW Sol.EwAddF32.ut) vecR vecB vecG
#eval checkRun (runWith mutLane vecTbl) (vecW Sol.EwAddF32.ut) vecR vecB vecG
#eval checkRun (runWith mutWindow vecTbl) (vecW Sol.EwAddF32.ut) vecR vecB vecG
#eval checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.EwAddF32.ut).take 1) (tailR.take 2) [] []
#eval checkRun (runWith Sol.EwMaximumF32.body vecTbl) (vecW Sol.EwMinimumF32.ut) vecR vecB vecG

set_option maxRecDepth 100000 in
theorem lane_vec : checkRun (runWith mutLane vecTbl) (vecW Sol.EwAddF32.ut) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : checkRun (runWith mutWindow vecTbl) (vecW Sol.EwAddF32.ut) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.EwAddF32.ut).take 1) (tailR.take 2) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem max_as_min : checkRun (runWith Sol.EwMaximumF32.body vecTbl) (vecW Sol.EwMinimumF32.ut) vecR vecB vecG = true := by
  decide
end Sol.F32Calib
