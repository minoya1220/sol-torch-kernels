import Sol.UsNegF32
import Sol.UsAbsF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the strided one-input fp32 proof: the per-kernel checks it rests on must fail on
deliberately wrong builds of the neg kernel (the second vector lane reads one element past its strided
address; the second tail element is stored one element too far) and on the abs kernel paired with
neg's value function. Every `theorem` below must fail to build. -/
namespace Sol.UsCalib

def negLane : Stmt := stmt_of% (mutate (include_str "neg_f32_s.ptx") 82 "%r29, [%rd42]" "%r29, [%rd42+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def negTail : Stmt := stmt_of% (mutate (include_str "neg_f32_s.ptx") 122 "[%rd5+4], %r23" "[%rd5+8], %r23") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

#eval (F32S.kernel Sol.UsNegF32.ut).runs Sol.UsNegF32.body (F32S.kernel Sol.UsNegF32.ut).vec
#eval (F32S.kernel Sol.UsNegF32.ut).runs negLane (F32S.kernel Sol.UsNegF32.ut).vec
#eval (F32S.kernel Sol.UsNegF32.ut).runs negTail ((F32S.kernel Sol.UsNegF32.ut).tailP 2)
#eval (F32S.kernel Sol.UsNegF32.ut).runs Sol.UsAbsF32.body (F32S.kernel Sol.UsNegF32.ut).vec

theorem neg_lane : (F32S.kernel Sol.UsNegF32.ut).runs negLane (F32S.kernel Sol.UsNegF32.ut).vec = true := by
  decide
theorem neg_tail : (F32S.kernel Sol.UsNegF32.ut).runs negTail ((F32S.kernel Sol.UsNegF32.ut).tailP 2) = true := by
  decide
theorem abs_as_neg : (F32S.kernel Sol.UsNegF32.ut).runs Sol.UsAbsF32.body (F32S.kernel Sol.UsNegF32.ut).vec = true := by
  decide
end Sol.UsCalib
