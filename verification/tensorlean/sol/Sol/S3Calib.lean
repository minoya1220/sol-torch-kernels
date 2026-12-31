import Sol.S3AddcmulF32
import Sol.S3AddcdivF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 three-input proof with all inputs strided: the per-kernel checks it rests on
must fail on deliberately wrong builds of the addcmul kernel (the second input's second vector lane
reads one element past its strided address; the second tail element is stored one element too far) and
on the addcdiv kernel paired with addcmul's value function. Every `theorem` below must fail to build. -/
namespace Sol.S3Calib

def amLane : Stmt := stmt_of% (mutate (include_str "addcmul_f32_sss.ptx") 112 "%r47, [%rd88]" "%r47, [%rd88+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def amTail : Stmt := stmt_of% (mutate (include_str "addcmul_f32_sss.ptx") 185 "[%rd7+4], %r33" "[%rd7+8], %r33") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval F32.checkRun (F32S3.runWith Sol.S3AddcmulF32.body F32S3.vecTbl) (F32S3.N.vecW Sol.S3AddcmulF32.tt) F32S3.N.vecR F32S3.N.vecB F32S3.N.vecG
#eval F32.checkRun (F32S3.runWith amLane F32S3.vecTbl) (F32S3.N.vecW Sol.S3AddcmulF32.tt) F32S3.N.vecR F32S3.N.vecB F32S3.N.vecG
#eval F32.checkRun (F32S3.runWith amTail (F32S3.tailTbl 2)) ((F32S3.N.tailW Sol.S3AddcmulF32.tt).take 2) (F32S3.N.tailR.take 6) [] []
#eval F32.checkRun (F32S3.runWith Sol.S3AddcdivF32.body F32S3.vecTbl) (F32S3.N.vecW Sol.S3AddcmulF32.tt) F32S3.N.vecR F32S3.N.vecB F32S3.N.vecG

set_option maxRecDepth 100000 in
theorem am_lane : F32.checkRun (F32S3.runWith amLane F32S3.vecTbl) (F32S3.N.vecW Sol.S3AddcmulF32.tt) F32S3.N.vecR F32S3.N.vecB F32S3.N.vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem am_tail : F32.checkRun (F32S3.runWith amTail (F32S3.tailTbl 2)) ((F32S3.N.tailW Sol.S3AddcmulF32.tt).take 2) (F32S3.N.tailR.take 6) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem addcdiv_as_addcmul : F32.checkRun (F32S3.runWith Sol.S3AddcdivF32.body F32S3.vecTbl) (F32S3.N.vecW Sol.S3AddcmulF32.tt) F32S3.N.vecR F32S3.N.vecB F32S3.N.vecG = true := by
  decide
end Sol.S3Calib
