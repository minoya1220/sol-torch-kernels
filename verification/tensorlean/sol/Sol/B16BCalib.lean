import Sol.BcAdd
import Sol.BcSub
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the bf16/fp16 broadcast proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the bf16 broadcast add kernel (two output cells swapped in the vector
store; the first tail element reading the broadcast input one element further on) and on the
broadcast sub kernel paired with add's value functions. Every `theorem` below must fail to build. -/
namespace Sol.B16BCalib
open Sol.B16B Sol.B16B.N

def mutLane : Stmt := stmt_of% (mutate (include_str "add_bf16_bc10.ptx") 123 "[%rd35], {%r21, %r22, %r23, %r24}" "[%rd35], {%r22, %r21, %r23, %r24}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def mutTail : Stmt := stmt_of% (mutate (include_str "add_bf16_bc10.ptx") 133 "%rs2, [%rd2]" "%rs2, [%rd2+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs Sol.BcAdd.body (kernel Sol.BcAdd.ut Sol.BcAdd.vf).vec
#eval (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs mutLane (kernel Sol.BcAdd.ut Sol.BcAdd.vf).vec
#eval (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs mutTail ((kernel Sol.BcAdd.ut Sol.BcAdd.vf).tailP 1)
#eval (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs Sol.BcSub.body (kernel Sol.BcAdd.ut Sol.BcAdd.vf).vec

set_option maxRecDepth 100000 in
theorem lane_vec : (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs mutLane (kernel Sol.BcAdd.ut Sol.BcAdd.vf).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs mutTail ((kernel Sol.BcAdd.ut Sol.BcAdd.vf).tailP 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : (kernel Sol.BcAdd.ut Sol.BcAdd.vf).runs Sol.BcSub.body (kernel Sol.BcAdd.ut Sol.BcAdd.vf).vec = true := by
  decide
end Sol.B16BCalib
