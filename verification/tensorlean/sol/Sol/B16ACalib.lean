import Sol.BaAdd
import Sol.BaSub
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the bf16/fp16 first-input broadcast proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the bf16 first-input broadcast add kernel (two output cells swapped in the vector
store; the first tail element reading the broadcast input one element further on) and on the
first-input broadcast sub kernel paired with add's value functions. Every `theorem` below must fail to build. -/
namespace Sol.B16ACalib
open Sol.B16A Sol.B16A.N

def mutLane : Stmt := stmt_of% (mutate (include_str "add_bf16_bc01.ptx") 123 "[%rd35], {%r21, %r22, %r23, %r24}" "[%rd35], {%r22, %r21, %r23, %r24}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutTail : Stmt := stmt_of% (mutate (include_str "add_bf16_bc01.ptx") 132 "%rs2, [%rd1]" "%rs2, [%rd1+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval AddSym.checkRun (runWith Sol.BaAdd.body vecTbl) (vecW Sol.BaAdd.vf) vecR vecB vecG
#eval AddSym.checkRun (runWith mutLane vecTbl) (vecW Sol.BaAdd.vf) vecR vecB vecG
#eval AddSym.checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.BaAdd.ut).take 1) (tailR.take 2) [] []
#eval AddSym.checkRun (runWith Sol.BaSub.body vecTbl) (vecW Sol.BaAdd.vf) vecR vecB vecG

set_option maxRecDepth 100000 in
theorem lane_vec : AddSym.checkRun (runWith mutLane vecTbl) (vecW Sol.BaAdd.vf) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : AddSym.checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.BaAdd.ut).take 1) (tailR.take 2) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : AddSym.checkRun (runWith Sol.BaSub.body vecTbl) (vecW Sol.BaAdd.vf) vecR vecB vecG = true := by
  decide
end Sol.B16ACalib
