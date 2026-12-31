import Sol.SsAddF32
import Sol.SsSubF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 two-input proof with both inputs strided: the per-kernel checks it rests on
must fail on deliberately wrong builds of the add kernel (the second input's second vector lane reads
one element past its strided address; the second tail element is stored one element too far) and on the
sub kernel paired with add's value function. Every `theorem` below must fail to build. -/
namespace Sol.SsCalib

def addLane : Stmt := stmt_of% (mutate (include_str "add_f32_ss.ptx") 103 "%r40, [%rd69]" "%r40, [%rd69+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def addTail : Stmt := stmt_of% (mutate (include_str "add_f32_ss.ptx") 154 "[%rd6+4], %r28" "[%rd6+8], %r28") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval (F32SS.kernel Sol.SsAddF32.bt).runs Sol.SsAddF32.body (F32SS.kernel Sol.SsAddF32.bt).vec
#eval (F32SS.kernel Sol.SsAddF32.bt).runs addLane (F32SS.kernel Sol.SsAddF32.bt).vec
#eval (F32SS.kernel Sol.SsAddF32.bt).runs addTail ((F32SS.kernel Sol.SsAddF32.bt).tailP 2)
#eval (F32SS.kernel Sol.SsAddF32.bt).runs Sol.SsSubF32.body (F32SS.kernel Sol.SsAddF32.bt).vec

theorem add_lane : (F32SS.kernel Sol.SsAddF32.bt).runs addLane (F32SS.kernel Sol.SsAddF32.bt).vec = true := by
  decide
theorem add_tail : (F32SS.kernel Sol.SsAddF32.bt).runs addTail ((F32SS.kernel Sol.SsAddF32.bt).tailP 2) = true := by
  decide
theorem sub_as_add : (F32SS.kernel Sol.SsAddF32.bt).runs Sol.SsSubF32.body (F32SS.kernel Sol.SsAddF32.bt).vec = true := by
  decide
end Sol.SsCalib
