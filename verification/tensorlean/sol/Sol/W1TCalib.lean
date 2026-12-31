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

#eval (V1T.kernel Sol.W1ClampF32.u).runs Sol.W1ClampF32.body (V1T.kernel Sol.W1ClampF32.u).vec
#eval (V1T.kernel Sol.W1ClampF32.u).runs clampStore (V1T.kernel Sol.W1ClampF32.u).vec
#eval (V1T.kernel Sol.W1ClampF32.u).runs clampRead (V1T.kernel Sol.W1ClampF32.u).vec
#eval (V1T.kernel Sol.W1AddcmulF32.u).runs Sol.W1AddcdivF32.body (V1T.kernel Sol.W1AddcmulF32.u).vec

theorem clamp_store : (V1T.kernel Sol.W1ClampF32.u).runs clampStore (V1T.kernel Sol.W1ClampF32.u).vec = true := by
  decide
theorem clamp_read : (V1T.kernel Sol.W1ClampF32.u).runs clampRead (V1T.kernel Sol.W1ClampF32.u).vec = true := by
  decide
theorem addcdiv_as_addcmul : (V1T.kernel Sol.W1AddcmulF32.u).runs Sol.W1AddcdivF32.body (V1T.kernel Sol.W1AddcmulF32.u).vec = true := by
  decide
def bClampStore : Stmt := stmt_of% (mutate (include_str "clamp_bf16_v1.ptx") 98 "[%rd21], %rs7" "[%rd21+2], %rs7") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bClampRead : Stmt := stmt_of% (mutate (include_str "clamp_bf16_v1.ptx") 86 "%rs3, [%rd18]" "%rs3, [%rd18+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

#eval (V1HT.kernel Sol.W1Clamp.u).runs Sol.W1Clamp.body (V1HT.kernel Sol.W1Clamp.u).vec
#eval (V1HT.kernel Sol.W1Clamp.u).runs bClampStore (V1HT.kernel Sol.W1Clamp.u).vec
#eval (V1HT.kernel Sol.W1Clamp.u).runs bClampRead (V1HT.kernel Sol.W1Clamp.u).vec
#eval (V1HT.kernel Sol.W1Clamp.u).runs Sol.W1Addcmul.body (V1HT.kernel Sol.W1Clamp.u).vec

theorem bf16_clamp_store : (V1HT.kernel Sol.W1Clamp.u).runs bClampStore (V1HT.kernel Sol.W1Clamp.u).vec = true := by
  decide
theorem bf16_clamp_read : (V1HT.kernel Sol.W1Clamp.u).runs bClampRead (V1HT.kernel Sol.W1Clamp.u).vec = true := by
  decide
theorem bf16_addcmul_as_clamp : (V1HT.kernel Sol.W1Clamp.u).runs Sol.W1Addcmul.body (V1HT.kernel Sol.W1Clamp.u).vec = true := by
  decide
end Sol.W1TCalib
