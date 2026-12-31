import Sol.W1NegF32
import Sol.W1AbsF32
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the vector-width-1 one-input fp32 proof: the per-kernel checks it rests on must fail
on deliberately wrong builds of the neg kernel (the store moved one element on; the input read one
element on) and on the abs kernel paired with neg's value function. Every `theorem` below must fail
to build. -/
namespace Sol.W1UCalib

def negStore : Stmt := stmt_of% (mutate (include_str "neg_f32_v1.ptx") 70 "[%rd11], %r19" "[%rd11+4], %r19") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"
def negRead : Stmt := stmt_of% (mutate (include_str "neg_f32_v1.ptx") 65 "%r18, [%rd8]" "%r18, [%rd8+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32_Int32_0"

#eval (V1U.kernel Sol.W1NegF32.u).runs Sol.W1NegF32.body (V1U.kernel Sol.W1NegF32.u).vec
#eval (V1U.kernel Sol.W1NegF32.u).runs negStore (V1U.kernel Sol.W1NegF32.u).vec
#eval (V1U.kernel Sol.W1NegF32.u).runs negRead (V1U.kernel Sol.W1NegF32.u).vec
#eval (V1U.kernel Sol.W1NegF32.u).runs Sol.W1AbsF32.body (V1U.kernel Sol.W1NegF32.u).vec

theorem neg_store : (V1U.kernel Sol.W1NegF32.u).runs negStore (V1U.kernel Sol.W1NegF32.u).vec = true := by
  decide
theorem neg_read : (V1U.kernel Sol.W1NegF32.u).runs negRead (V1U.kernel Sol.W1NegF32.u).vec = true := by
  decide
theorem abs_as_neg : (V1U.kernel Sol.W1NegF32.u).runs Sol.W1AbsF32.body (V1U.kernel Sol.W1NegF32.u).vec = true := by
  decide
end Sol.W1UCalib
