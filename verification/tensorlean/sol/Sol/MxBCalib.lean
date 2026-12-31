import Sol.MxAdd
import Sol.MxSub
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the 16-bit two-input proof with a contiguous first input and a strided second input:
the per-kernel checks it rests on must fail on deliberately wrong builds of the bf16 add kernel (the
second input's second element in a full window is read one element past its strided address; the second
tail element is stored one element too far) and on the sub kernel paired with add's value functions.
Every `theorem` below must fail to build. -/
namespace Sol.MxBCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_bf16_cs.ptx") 112 "%rs34, [%rd70]" "%rs34, [%rd70+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_bf16_cs.ptx") 174 "[%rd8+2], %rs6" "[%rd8+4], %rs6") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

#eval AddSym.checkRun (B16M.runWith Sol.MxAdd.body B16M.vecTbl) (B16M.N.vecW Sol.MxAdd.vt) B16M.N.vecR B16M.N.vecB B16M.N.vecG
#eval AddSym.checkRun (B16M.runWith addLane B16M.vecTbl) (B16M.N.vecW Sol.MxAdd.vt) B16M.N.vecR B16M.N.vecB B16M.N.vecG
#eval AddSym.checkRun (B16M.runWith addTail (B16M.tailTbl 2)) ((B16M.N.tail7W Sol.MxAdd.bt).take 2) (B16M.N.tail7R.take 4) [] []
#eval AddSym.checkRun (B16M.runWith Sol.MxSub.body B16M.vecTbl) (B16M.N.vecW Sol.MxAdd.vt) B16M.N.vecR B16M.N.vecB B16M.N.vecG

theorem add_lane : AddSym.checkRun (B16M.runWith addLane B16M.vecTbl) (B16M.N.vecW Sol.MxAdd.vt) B16M.N.vecR B16M.N.vecB B16M.N.vecG = true := by
  decide
theorem add_tail : AddSym.checkRun (B16M.runWith addTail (B16M.tailTbl 2)) ((B16M.N.tail7W Sol.MxAdd.bt).take 2) (B16M.N.tail7R.take 4) [] [] = true := by
  decide
theorem sub_as_add : AddSym.checkRun (B16M.runWith Sol.MxSub.body B16M.vecTbl) (B16M.N.vecW Sol.MxAdd.vt) B16M.N.vecR B16M.N.vecB B16M.N.vecG = true := by
  decide
end Sol.MxBCalib
