import Sol.TernAddcmulF32
import Sol.TernAddcdivF32
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 three-input proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of addcmul (vector lanes swapped, window stride halved, first tail element
multiplying the third input by itself) and on addcdiv paired with addcmul's operation. Every
`theorem` below must fail to build. -/
namespace Sol.F32TCalib
open Sol.F32T Sol.F32T.N

def mutLane : Stmt := stmt_of% (include_str "addcmul_f32_mut_lane.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutWindow : Stmt := stmt_of% (include_str "addcmul_f32_mut_window.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutTail : Stmt := stmt_of% (include_str "addcmul_f32_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval F32.checkRun (runWith Sol.TernAddcmulF32.body vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG
#eval F32.checkRun (runWith mutLane vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG
#eval F32.checkRun (runWith mutWindow vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG
#eval F32.checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.TernAddcmulF32.ut).take 1) (tailR.take 3) [] []
#eval F32.checkRun (runWith Sol.TernAddcdivF32.body vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG

set_option maxRecDepth 100000 in
theorem lane_vec : F32.checkRun (runWith mutLane vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : F32.checkRun (runWith mutWindow vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : F32.checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.TernAddcmulF32.ut).take 1) (tailR.take 3) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem addcdiv_as_addcmul : F32.checkRun (runWith Sol.TernAddcdivF32.body vecTbl) (vecW Sol.TernAddcmulF32.ut) vecR vecB vecG = true := by
  decide
end Sol.F32TCalib
