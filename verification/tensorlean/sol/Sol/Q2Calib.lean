import Sol.Q2NegF32
import Sol.Q2AbsF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the fp32 one-input proof with two outer dimensions: the per-kernel checks it rests on
must fail on deliberately wrong builds of the neg kernel (the input's row start uses its second outer
stride in place of its first; the second tail element is stored one element too far) and on the abs
kernel paired with neg's value function. Every `theorem` below must fail to build. -/
namespace Sol.Q2Calib

def negStride : Stmt := stmt_of% (mutate (include_str "neg_f32_o2.ptx") 62 "%r22, %r20, %r5, %r21" "%r22, %r20, %r6, %r21") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32_Int32_0"
def negTail : Stmt := stmt_of% (mutate (include_str "neg_f32_o2.ptx") 128 "[%rd7+4], %r30" "[%rd7+8], %r30") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32Int32_Int32Int32Int32Int32_Int32_0"

set_option maxRecDepth 100000

#eval (F32Q.kernel Sol.Q2NegF32.ut).runs Sol.Q2NegF32.body (F32Q.kernel Sol.Q2NegF32.ut).vec
#eval (F32Q.kernel Sol.Q2NegF32.ut).runs negStride (F32Q.kernel Sol.Q2NegF32.ut).vec
#eval (F32Q.kernel Sol.Q2NegF32.ut).runs negTail ((F32Q.kernel Sol.Q2NegF32.ut).tailP 2)
#eval (F32Q.kernel Sol.Q2NegF32.ut).runs Sol.Q2AbsF32.body (F32Q.kernel Sol.Q2NegF32.ut).vec

theorem neg_stride : (F32Q.kernel Sol.Q2NegF32.ut).runs negStride (F32Q.kernel Sol.Q2NegF32.ut).vec = true := by
  decide
theorem neg_tail : (F32Q.kernel Sol.Q2NegF32.ut).runs negTail ((F32Q.kernel Sol.Q2NegF32.ut).tailP 2) = true := by
  decide
theorem abs_as_neg : (F32Q.kernel Sol.Q2NegF32.ut).runs Sol.Q2AbsF32.body (F32Q.kernel Sol.Q2NegF32.ut).vec = true := by
  decide
end Sol.Q2Calib
