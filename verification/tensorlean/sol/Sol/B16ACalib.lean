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

#eval (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs Sol.BaAdd.body (kernel Sol.BaAdd.ut Sol.BaAdd.vf).vec
#eval (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs mutLane (kernel Sol.BaAdd.ut Sol.BaAdd.vf).vec
#eval (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs mutTail ((kernel Sol.BaAdd.ut Sol.BaAdd.vf).tailP 1)
#eval (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs Sol.BaSub.body (kernel Sol.BaAdd.ut Sol.BaAdd.vf).vec

set_option maxRecDepth 100000 in
theorem lane_vec : (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs mutLane (kernel Sol.BaAdd.ut Sol.BaAdd.vf).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem tail_one : (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs mutTail ((kernel Sol.BaAdd.ut Sol.BaAdd.vf).tailP 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : (kernel Sol.BaAdd.ut Sol.BaAdd.vf).runs Sol.BaSub.body (kernel Sol.BaAdd.ut Sol.BaAdd.vf).vec = true := by
  decide
end Sol.B16ACalib
