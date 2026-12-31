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

#eval F32.checkRun (V1U.runWith Sol.W1NegF32.body V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] []
#eval F32.checkRun (V1U.runWith negStore V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] []
#eval F32.checkRun (V1U.runWith negRead V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] []
#eval F32.checkRun (V1U.runWith Sol.W1AbsF32.body V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] []

theorem neg_store : F32.checkRun (V1U.runWith negStore V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] [] = true := by
  decide
theorem neg_read : F32.checkRun (V1U.runWith negRead V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] [] = true := by
  decide
theorem abs_as_neg : F32.checkRun (V1U.runWith Sol.W1AbsF32.body V1U.workTbl) (V1U.N.workW Sol.W1NegF32.u) V1U.N.workR [] [] = true := by
  decide
end Sol.W1UCalib
