import Sol.NxAdd
import Sol.NxSub
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the 16-bit two-input proof with a strided first input and a contiguous second input:
the per-kernel checks it rests on must fail on deliberately wrong builds of the bf16 add kernel (the
first input's second element in a full window is read one element past its strided address; the second
tail element is stored one element too far) and on the sub kernel paired with add's value functions.
Every `theorem` below must fail to build. -/
namespace Sol.NxBCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_bf16_sc.ptx") 91 "%rs2, [%rd68]" "%rs2, [%rd68+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_bf16_sc.ptx") 174 "[%rd8+2], %rs14" "[%rd8+4], %rs14") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

#eval AddSym.checkRun (B16N.runWith Sol.NxAdd.body B16N.vecTbl) (B16N.N.vecW Sol.NxAdd.vt) B16N.N.vecR B16N.N.vecB B16N.N.vecG
#eval AddSym.checkRun (B16N.runWith addLane B16N.vecTbl) (B16N.N.vecW Sol.NxAdd.vt) B16N.N.vecR B16N.N.vecB B16N.N.vecG
#eval AddSym.checkRun (B16N.runWith addTail (B16N.tailTbl 2)) ((B16N.N.tail7W Sol.NxAdd.bt).take 2) (B16N.N.tail7R.take 4) [] []
#eval AddSym.checkRun (B16N.runWith Sol.NxSub.body B16N.vecTbl) (B16N.N.vecW Sol.NxAdd.vt) B16N.N.vecR B16N.N.vecB B16N.N.vecG

theorem add_lane : AddSym.checkRun (B16N.runWith addLane B16N.vecTbl) (B16N.N.vecW Sol.NxAdd.vt) B16N.N.vecR B16N.N.vecB B16N.N.vecG = true := by
  decide
theorem add_tail : AddSym.checkRun (B16N.runWith addTail (B16N.tailTbl 2)) ((B16N.N.tail7W Sol.NxAdd.bt).take 2) (B16N.N.tail7R.take 4) [] [] = true := by
  decide
theorem sub_as_add : AddSym.checkRun (B16N.runWith Sol.NxSub.body B16N.vecTbl) (B16N.N.vecW Sol.NxAdd.vt) B16N.N.vecR B16N.N.vecB B16N.N.vecG = true := by
  decide
end Sol.NxBCalib
