import Sol.W1ClampF32
import Sol.W1AddcmulF32
import Sol.W1AddcdivF32
import Sol.W1Clamp
import Sol.W1Addcmul
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the vector-width-1 three-input fp32 proof: the per-kernel checks it rests on must
fail on deliberately wrong builds of the clamp kernel (the store moved one element on; the third input
read one element on) and on the addcdiv kernel paired with addcmul's value function, and the same two
mutations of the bf16 clamp kernel plus bf16 addcmul paired with clamp's value function. Every `theorem`
below must fail to build. -/
namespace Sol.W1TCalib

def clampStore : Stmt := stmt_of% (mutate (include_str "clamp_f32_v1.ptx") 97 "[%rd21], %r28" "[%rd21+4], %r28") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def clampRead : Stmt := stmt_of% (mutate (include_str "clamp_f32_v1.ptx") 85 "%r24, [%rd18]" "%r24, [%rd18+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval F32.checkRun (V1T.runWith Sol.W1ClampF32.body V1T.workTbl) (V1T.N.workW Sol.W1ClampF32.u) V1T.N.workR [] []
#eval F32.checkRun (V1T.runWith clampStore V1T.workTbl) (V1T.N.workW Sol.W1ClampF32.u) V1T.N.workR [] []
#eval F32.checkRun (V1T.runWith clampRead V1T.workTbl) (V1T.N.workW Sol.W1ClampF32.u) V1T.N.workR [] []
#eval F32.checkRun (V1T.runWith Sol.W1AddcdivF32.body V1T.workTbl) (V1T.N.workW Sol.W1AddcmulF32.u) V1T.N.workR [] []

theorem clamp_store : F32.checkRun (V1T.runWith clampStore V1T.workTbl) (V1T.N.workW Sol.W1ClampF32.u) V1T.N.workR [] [] = true := by
  decide
theorem clamp_read : F32.checkRun (V1T.runWith clampRead V1T.workTbl) (V1T.N.workW Sol.W1ClampF32.u) V1T.N.workR [] [] = true := by
  decide
theorem addcdiv_as_addcmul : F32.checkRun (V1T.runWith Sol.W1AddcdivF32.body V1T.workTbl) (V1T.N.workW Sol.W1AddcmulF32.u) V1T.N.workR [] [] = true := by
  decide
def bClampStore : Stmt := stmt_of% (mutate (include_str "clamp_bf16_v1.ptx") 98 "[%rd21], %rs7" "[%rd21+2], %rs7") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bClampRead : Stmt := stmt_of% (mutate (include_str "clamp_bf16_v1.ptx") 86 "%rs3, [%rd18]" "%rs3, [%rd18+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval F32.checkRun (V1HT.runWith Sol.W1Clamp.body V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] []
#eval F32.checkRun (V1HT.runWith bClampStore V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] []
#eval F32.checkRun (V1HT.runWith bClampRead V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] []
#eval F32.checkRun (V1HT.runWith Sol.W1Addcmul.body V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] []

theorem bf16_clamp_store : F32.checkRun (V1HT.runWith bClampStore V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] [] = true := by
  decide
theorem bf16_clamp_read : F32.checkRun (V1HT.runWith bClampRead V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] [] = true := by
  decide
theorem bf16_addcmul_as_clamp : F32.checkRun (V1HT.runWith Sol.W1Addcmul.body V1HT.workTbl) (V1HT.N.workW Sol.W1Clamp.u) V1HT.N.workR [] [] = true := by
  decide
end Sol.W1TCalib
