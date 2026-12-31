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

#eval F32.checkRun (V1HU.runWith Sol.W1Neg.body V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] []
#eval F32.checkRun (V1HU.runWith negStore V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] []
#eval F32.checkRun (V1HU.runWith negRead V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] []
#eval F32.checkRun (V1HU.runWith Sol.W1Abs.body V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] []

theorem neg_store : F32.checkRun (V1HU.runWith negStore V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] [] = true := by
  decide
theorem neg_read : F32.checkRun (V1HU.runWith negRead V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] [] = true := by
  decide
theorem abs_as_neg : F32.checkRun (V1HU.runWith Sol.W1Abs.body V1HU.workTbl) (V1HU.N.workW Sol.W1Neg.u) V1HU.N.workR [] [] = true := by
  decide
end Sol.W1HUCalib
