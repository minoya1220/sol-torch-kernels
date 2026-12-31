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

#eval (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs Sol.BcAddF32.body (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).vec
#eval (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs mutLane (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).vec
#eval (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs mutTail ((kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).tailP 1)
#eval (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs Sol.BcSubF32.body (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).vec

set_option maxRecDepth 100000 in
theorem lane_vec : (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs mutLane (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs mutTail ((kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).tailP 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).runs Sol.BcSubF32.body (kernel Sol.BcAddF32.ut Sol.BcAddF32.vf).vec = true := by
  decide
end Sol.F32BCalib
