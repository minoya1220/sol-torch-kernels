import Sol.SsAdd
import Sol.SsSub
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the 16-bit two-input proof with both inputs strided: the per-kernel checks it rests
on must fail on deliberately wrong builds of the bf16 add kernel (the second input's second read of a
full window one element past its strided address; the second tail element stored one element too far)
and on the sub kernel paired with add's value functions. Every `theorem` below must fail to build. -/
namespace Sol.SsBCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_bf16_ss.ptx") 113 "%rs34, [%rd110]" "%rs34, [%rd110+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_bf16_ss.ptx") 180 "[%rd6+2], %rs6" "[%rd6+4], %rs6") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval AddSym.checkRun (UsBB.runWith Sol.SsAdd.body UsBB.vecTbl) (UsBB.N.vecW Sol.SsAdd.qt) UsBB.N.vecR UsBB.N.vecB UsBB.N.vecG
#eval AddSym.checkRun (UsBB.runWith addLane UsBB.vecTbl) (UsBB.N.vecW Sol.SsAdd.qt) UsBB.N.vecR UsBB.N.vecB UsBB.N.vecG
#eval AddSym.checkRun (UsBB.runWith addTail (UsBB.tailTbl 2)) ((UsBB.N.tail7W Sol.SsAdd.bt).take 2) (UsBB.N.tail7R.take 4) [] []
#eval AddSym.checkRun (UsBB.runWith Sol.SsSub.body UsBB.vecTbl) (UsBB.N.vecW Sol.SsAdd.qt) UsBB.N.vecR UsBB.N.vecB UsBB.N.vecG

set_option maxRecDepth 100000 in
theorem add_lane : AddSym.checkRun (UsBB.runWith addLane UsBB.vecTbl) (UsBB.N.vecW Sol.SsAdd.qt) UsBB.N.vecR UsBB.N.vecB UsBB.N.vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem add_tail : AddSym.checkRun (UsBB.runWith addTail (UsBB.tailTbl 2)) ((UsBB.N.tail7W Sol.SsAdd.bt).take 2) (UsBB.N.tail7R.take 4) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : AddSym.checkRun (UsBB.runWith Sol.SsSub.body UsBB.vecTbl) (UsBB.N.vecW Sol.SsAdd.qt) UsBB.N.vecR UsBB.N.vecB UsBB.N.vecG = true := by
  decide
end Sol.SsBCalib
