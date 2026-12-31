import Sol.W1Neg
import Sol.W1Abs
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the vector-width-1 one-input 16-bit proof: the per-kernel checks it rests on must fail
on deliberately wrong builds of the bf16 neg kernel (the store moved one element on; the input read one
element on) and on the abs kernel paired with neg's value function. Every `theorem` below must fail
to build. -/
namespace Sol.W1HUCalib

def negStore : Stmt := stmt_of% (mutate (include_str "neg_bf16_v1.ptx") 71 "[%rd11], %rs2" "[%rd11+2], %rs2") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
def negRead : Stmt := stmt_of% (mutate (include_str "neg_bf16_v1.ptx") 66 "%rs1, [%rd8]" "%rs1, [%rd8+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"

#eval (V1HU.kernel Sol.W1Neg.u).runs Sol.W1Neg.body (V1HU.kernel Sol.W1Neg.u).vec
#eval (V1HU.kernel Sol.W1Neg.u).runs negStore (V1HU.kernel Sol.W1Neg.u).vec
#eval (V1HU.kernel Sol.W1Neg.u).runs negRead (V1HU.kernel Sol.W1Neg.u).vec
#eval (V1HU.kernel Sol.W1Neg.u).runs Sol.W1Abs.body (V1HU.kernel Sol.W1Neg.u).vec

theorem neg_store : (V1HU.kernel Sol.W1Neg.u).runs negStore (V1HU.kernel Sol.W1Neg.u).vec = true := by
  decide
theorem neg_read : (V1HU.kernel Sol.W1Neg.u).runs negRead (V1HU.kernel Sol.W1Neg.u).vec = true := by
  decide
theorem abs_as_neg : (V1HU.kernel Sol.W1Neg.u).runs Sol.W1Abs.body (V1HU.kernel Sol.W1Neg.u).vec = true := by
  decide
end Sol.W1HUCalib
