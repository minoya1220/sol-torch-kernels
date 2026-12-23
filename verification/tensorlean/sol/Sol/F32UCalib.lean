import Sol.UnNegF32
import Sol.UnAbsF32
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 one-input proof: the per-kernel checks it rests on must fail on
deliberately wrong builds (vector lanes swapped, window stride halved, second tail element using abs)
and on a kernel paired with the wrong operation. Every `theorem` below must fail to build. -/
namespace Sol.F32UCalib
open Sol.F32U Sol.F32U.N

def mutLane : Stmt := stmt_of% (include_str "neg_f32_mut_lane.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def mutWindow : Stmt := stmt_of% (include_str "neg_f32_mut_window.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def mutTail : Stmt := stmt_of% (include_str "neg_f32_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

#eval F32.checkRun (runWith Sol.UnNegF32.body vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG
#eval F32.checkRun (runWith mutLane vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG
#eval F32.checkRun (runWith mutWindow vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG
#eval F32.checkRun (runWith mutTail (tailTbl 2)) ((tailW Sol.UnNegF32.ut).take 2) (tailR.take 2) [] []
#eval F32.checkRun (runWith Sol.UnAbsF32.body vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG

set_option maxRecDepth 100000 in
theorem lane_vec : F32.checkRun (runWith mutLane vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : F32.checkRun (runWith mutWindow vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_two : F32.checkRun (runWith mutTail (tailTbl 2)) ((tailW Sol.UnNegF32.ut).take 2) (tailR.take 2) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem abs_as_neg : F32.checkRun (runWith Sol.UnAbsF32.body vecTbl) (vecW Sol.UnNegF32.ut) vecR vecB vecG = true := by
  decide
end Sol.F32UCalib
