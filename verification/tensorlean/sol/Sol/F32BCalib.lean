import Sol.BcAddF32
import Sol.BcSubF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 broadcast proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the broadcast add kernel (two vector lanes swapped in the store; the
first tail element reading the broadcast input one element further on) and on the broadcast sub
kernel paired with add's value functions. Every `theorem` below must fail to build. -/
namespace Sol.F32BCalib
open Sol.F32B Sol.F32B.N

def mutLane : Stmt := stmt_of% (mutate (include_str "add_f32_bc10.ptx") 105 "[%rd30], {%r40, %r41, %r44, %r45}" "[%rd30], {%r41, %r40, %r44, %r45}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutTail : Stmt := stmt_of% (mutate (include_str "add_f32_bc10.ptx") 115 "%r22, [%rd2]" "%r22, [%rd2+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval F32.checkRun (runWith Sol.BcAddF32.body vecTbl) (vecW Sol.BcAddF32.vf) vecR vecB vecG
#eval F32.checkRun (runWith mutLane vecTbl) (vecW Sol.BcAddF32.vf) vecR vecB vecG
#eval F32.checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.BcAddF32.ut).take 1) (tailR.take 2) [] []
#eval F32.checkRun (runWith Sol.BcSubF32.body vecTbl) (vecW Sol.BcAddF32.vf) vecR vecB vecG

set_option maxRecDepth 100000 in
theorem lane_vec : F32.checkRun (runWith mutLane vecTbl) (vecW Sol.BcAddF32.vf) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : F32.checkRun (runWith mutTail (tailTbl 1)) ((tailW Sol.BcAddF32.ut).take 1) (tailR.take 2) [] [] = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : F32.checkRun (runWith Sol.BcSubF32.body vecTbl) (vecW Sol.BcAddF32.vf) vecR vecB vecG = true := by
  decide
end Sol.F32BCalib
