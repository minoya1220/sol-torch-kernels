import Sol.SsAddF32
import Sol.SsSubF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof with both inputs strided: the per-kernel checks it rests on
must fail on deliberately wrong builds of the add kernel (the second input's second vector lane reads
one element past its strided address; the second tail element is stored one element too far) and on the
sub kernel paired with add's value function. Every `theorem` below must fail to build. -/
namespace Sol.SsCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_f32_ss.ptx") 103 "%r40, [%rd69]" "%r40, [%rd69+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_f32_ss.ptx") 154 "[%rd6+4], %r28" "[%rd6+8], %r28") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval F32.checkRun (F32SS.runWith Sol.SsAddF32.body F32SS.vecTbl) (F32SS.N.vecW Sol.SsAddF32.bt) F32SS.N.vecR F32SS.N.vecB F32SS.N.vecG
#eval F32.checkRun (F32SS.runWith addLane F32SS.vecTbl) (F32SS.N.vecW Sol.SsAddF32.bt) F32SS.N.vecR F32SS.N.vecB F32SS.N.vecG
#eval F32.checkRun (F32SS.runWith addTail (F32SS.tailTbl 2)) ((F32SS.N.tailW Sol.SsAddF32.bt).take 2) (F32SS.N.tailR.take 4) [] []
#eval F32.checkRun (F32SS.runWith Sol.SsSubF32.body F32SS.vecTbl) (F32SS.N.vecW Sol.SsAddF32.bt) F32SS.N.vecR F32SS.N.vecB F32SS.N.vecG

theorem add_lane : F32.checkRun (F32SS.runWith addLane F32SS.vecTbl) (F32SS.N.vecW Sol.SsAddF32.bt) F32SS.N.vecR F32SS.N.vecB F32SS.N.vecG = true := by
  decide
theorem add_tail : F32.checkRun (F32SS.runWith addTail (F32SS.tailTbl 2)) ((F32SS.N.tailW Sol.SsAddF32.bt).take 2) (F32SS.N.tailR.take 4) [] [] = true := by
  decide
theorem sub_as_add : F32.checkRun (F32SS.runWith Sol.SsSubF32.body F32SS.vecTbl) (F32SS.N.vecW Sol.SsAddF32.bt) F32SS.N.vecR F32SS.N.vecB F32SS.N.vecG = true := by
  decide
end Sol.SsCalib
