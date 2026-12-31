import Sol.NxAddF32
import Sol.NxSubF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof with a strided first input and a contiguous second input:
the per-kernel checks it rests on must fail on deliberately wrong builds of the add kernel (the first
input's second vector lane reads one element past its strided address; the second tail element is stored
one element too far) and on the sub kernel paired with add's value functions. Every `theorem` below
must fail to build. -/
namespace Sol.NxCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_f32_sc.ptx") 89 "%r3, [%rd47]" "%r3, [%rd47+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_f32_sc.ptx") 148 "[%rd8+4], %r31" "[%rd8+8], %r31") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

#eval F32.checkRun (F32N.runWith Sol.NxAddF32.body F32N.vecTbl) (F32N.N.vecW Sol.NxAddF32.vt) F32N.N.vecR F32N.N.vecB F32N.N.vecG
#eval F32.checkRun (F32N.runWith addLane F32N.vecTbl) (F32N.N.vecW Sol.NxAddF32.vt) F32N.N.vecR F32N.N.vecB F32N.N.vecG
#eval F32.checkRun (F32N.runWith addTail (F32N.tailTbl 2)) ((F32N.N.tailW Sol.NxAddF32.bt).take 2) (F32N.N.tailR.take 4) [] []
#eval F32.checkRun (F32N.runWith Sol.NxSubF32.body F32N.vecTbl) (F32N.N.vecW Sol.NxAddF32.vt) F32N.N.vecR F32N.N.vecB F32N.N.vecG

theorem add_lane : F32.checkRun (F32N.runWith addLane F32N.vecTbl) (F32N.N.vecW Sol.NxAddF32.vt) F32N.N.vecR F32N.N.vecB F32N.N.vecG = true := by
  decide
theorem add_tail : F32.checkRun (F32N.runWith addTail (F32N.tailTbl 2)) ((F32N.N.tailW Sol.NxAddF32.bt).take 2) (F32N.N.tailR.take 4) [] [] = true := by
  decide
theorem sub_as_add : F32.checkRun (F32N.runWith Sol.NxSubF32.body F32N.vecTbl) (F32N.N.vecW Sol.NxAddF32.vt) F32N.N.vecR F32N.N.vecB F32N.N.vecG = true := by
  decide
end Sol.NxCalib
