import Sol.UsNeg
import Sol.UsAbs
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the strided one-input 16-bit proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the bf16 neg kernel (the second input read of a full window reads one
element past its strided address; the second tail element is stored one element too far) and on the abs
kernel paired with neg's value function. Every `theorem` below must fail to build. -/
namespace Sol.UsBCalib

def negLane : Stmt := stmt_of% (mutate (include_str "neg_bf16_s.ptx") 84 "%rs18, [%rd63]" "%rs18, [%rd63+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
def negTail : Stmt := stmt_of% (mutate (include_str "neg_bf16_s.ptx") 140 "[%rd5+2], %rs4" "[%rd5+4], %rs4") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

#eval AddSym.checkRun (UsB.runWith Sol.UsNeg.body UsB.vecTbl) (UsB.N.vecW Sol.UsNeg.pt) UsB.N.vecR UsB.N.vecB UsB.N.vecG
#eval AddSym.checkRun (UsB.runWith negLane UsB.vecTbl) (UsB.N.vecW Sol.UsNeg.pt) UsB.N.vecR UsB.N.vecB UsB.N.vecG
#eval AddSym.checkRun (UsB.runWith negTail (UsB.tailTbl 2)) ((UsB.N.tail7W Sol.UsNeg.ut).take 2) (UsB.N.tail7R.take 2) [] []
#eval AddSym.checkRun (UsB.runWith Sol.UsAbs.body UsB.vecTbl) (UsB.N.vecW Sol.UsNeg.pt) UsB.N.vecR UsB.N.vecB UsB.N.vecG

set_option maxRecDepth 100000 in
theorem neg_lane : AddSym.checkRun (UsB.runWith negLane UsB.vecTbl) (UsB.N.vecW Sol.UsNeg.pt) UsB.N.vecR UsB.N.vecB UsB.N.vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem neg_tail : AddSym.checkRun (UsB.runWith negTail (UsB.tailTbl 2)) ((UsB.N.tail7W Sol.UsNeg.ut).take 2) (UsB.N.tail7R.take 2) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem abs_as_neg : AddSym.checkRun (UsB.runWith Sol.UsAbs.body UsB.vecTbl) (UsB.N.vecW Sol.UsNeg.pt) UsB.N.vecR UsB.N.vecB UsB.N.vecG = true := by
  decide
end Sol.UsBCalib
