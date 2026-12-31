import Sol.TernAddcmulF32
import Sol.TernAddcdivF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 three-input proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of addcmul (vector lanes swapped, window stride halved, first tail element
multiplying the third input by itself) and on addcdiv paired with addcmul's operation. Every
`theorem` below must fail to build. -/
namespace Sol.F32TCalib
open Sol.F32T Sol.F32T.N

def mutLane : Stmt := stmt_of% (mutate (include_str "addcmul_f32.ptx") 143 "[%rd39], {%r61, %r62, %r65, %r66}" "[%rd39], {%r62, %r61, %r65, %r66}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutWindow : Stmt := stmt_of% (mutate (include_str "addcmul_f32.ptx") 73 "%r30, %r29, 2" "%r30, %r29, 1") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def mutTail : Stmt := stmt_of% (mutate (include_str "addcmul_f32.ptx") 158 "%r34, %r32, %r33, %r31" "%r34, %r33, %r33, %r31") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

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
