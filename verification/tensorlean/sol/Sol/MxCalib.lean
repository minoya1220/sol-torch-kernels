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

#eval (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs Sol.MxAddF32.body (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).vec
#eval (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs addLane (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).vec
#eval (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs addTail ((F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).tailP 2)
#eval (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs Sol.MxSubF32.body (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).vec

theorem add_lane : (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs addLane (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).vec = true := by
  decide
theorem add_tail : (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs addTail ((F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).tailP 2) = true := by
  decide
theorem sub_as_add : (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).runs Sol.MxSubF32.body (F32M.kernel Sol.MxAddF32.bt Sol.MxAddF32.vt).vec = true := by
  decide
end Sol.MxCalib
