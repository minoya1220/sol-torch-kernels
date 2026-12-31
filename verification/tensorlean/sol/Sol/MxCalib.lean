import Sol.MxAddF32
import Sol.MxSubF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof with a contiguous first input and a strided second input:
the per-kernel checks it rests on must fail on deliberately wrong builds of the add kernel (the second
input's second vector lane reads one element past its strided address; the second tail element is stored
one element too far) and on the sub kernel paired with add's value functions. Every `theorem` below
must fail to build. -/
namespace Sol.MxCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_f32_cs.ptx") 104 "%r39, [%rd49]" "%r39, [%rd49+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_f32_cs.ptx") 148 "[%rd8+4], %r27" "[%rd8+8], %r27") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

#eval F32.checkRun (F32M.runWith Sol.MxAddF32.body F32M.vecTbl) (F32M.N.vecW Sol.MxAddF32.vt) F32M.N.vecR F32M.N.vecB F32M.N.vecG
#eval F32.checkRun (F32M.runWith addLane F32M.vecTbl) (F32M.N.vecW Sol.MxAddF32.vt) F32M.N.vecR F32M.N.vecB F32M.N.vecG
#eval F32.checkRun (F32M.runWith addTail (F32M.tailTbl 2)) ((F32M.N.tailW Sol.MxAddF32.bt).take 2) (F32M.N.tailR.take 4) [] []
#eval F32.checkRun (F32M.runWith Sol.MxSubF32.body F32M.vecTbl) (F32M.N.vecW Sol.MxAddF32.vt) F32M.N.vecR F32M.N.vecB F32M.N.vecG

theorem add_lane : F32.checkRun (F32M.runWith addLane F32M.vecTbl) (F32M.N.vecW Sol.MxAddF32.vt) F32M.N.vecR F32M.N.vecB F32M.N.vecG = true := by
  decide
theorem add_tail : F32.checkRun (F32M.runWith addTail (F32M.tailTbl 2)) ((F32M.N.tailW Sol.MxAddF32.bt).take 2) (F32M.N.tailR.take 4) [] [] = true := by
  decide
theorem sub_as_add : F32.checkRun (F32M.runWith Sol.MxSubF32.body F32M.vecTbl) (F32M.N.vecW Sol.MxAddF32.vt) F32M.N.vecR F32M.N.vecB F32M.N.vecG = true := by
  decide
end Sol.MxCalib
