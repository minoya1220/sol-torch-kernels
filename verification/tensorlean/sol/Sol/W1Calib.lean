import Sol.W1AddF32
import Sol.W1SubF32
import Sol.W1Add
import Sol.W1Sub
import Sol.Mutate
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Frontend

/-! Calibration of the vector-width-1 proofs: the per-kernel checks they rest on must fail on
deliberately wrong builds of the fp32 and bf16 add kernels (the store moved one element on; the first
input read one element on) and on the sub kernels paired with add's value function. Every `theorem`
below must fail to build. -/
namespace Sol.W1Calib

def f32Store : Stmt := stmt_of% (mutate (include_str "add_f32_v1.ptx") 80 "[%rd16], %r22" "[%rd16+4], %r22") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def f32Read : Stmt := stmt_of% (mutate (include_str "add_f32_v1.ptx") 74 "%r20, [%rd10]" "%r20, [%rd10+4]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bf16Store : Stmt := stmt_of% (mutate (include_str "add_bf16_v1.ptx") 81 "[%rd16], %rs3" "[%rd16+2], %rs3") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bf16Read : Stmt := stmt_of% (mutate (include_str "add_bf16_v1.ptx") 75 "%rs1, [%rd10]" "%rs1, [%rd10+2]") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"

#eval (V1.kernel Sol.W1AddF32.u).runs Sol.W1AddF32.body (V1.kernel Sol.W1AddF32.u).vec
#eval (V1.kernel Sol.W1AddF32.u).runs f32Store (V1.kernel Sol.W1AddF32.u).vec
#eval (V1.kernel Sol.W1AddF32.u).runs f32Read (V1.kernel Sol.W1AddF32.u).vec
#eval (V1.kernel Sol.W1AddF32.u).runs Sol.W1SubF32.body (V1.kernel Sol.W1AddF32.u).vec
#eval (V1H.kernel Sol.W1Add.u).runs Sol.W1Add.body (V1H.kernel Sol.W1Add.u).vec
#eval (V1H.kernel Sol.W1Add.u).runs bf16Store (V1H.kernel Sol.W1Add.u).vec
#eval (V1H.kernel Sol.W1Add.u).runs bf16Read (V1H.kernel Sol.W1Add.u).vec
#eval (V1H.kernel Sol.W1Add.u).runs Sol.W1Sub.body (V1H.kernel Sol.W1Add.u).vec

theorem f32_store : (V1.kernel Sol.W1AddF32.u).runs f32Store (V1.kernel Sol.W1AddF32.u).vec = true := by
  decide
theorem f32_read : (V1.kernel Sol.W1AddF32.u).runs f32Read (V1.kernel Sol.W1AddF32.u).vec = true := by
  decide
theorem f32_sub_as_add : (V1.kernel Sol.W1AddF32.u).runs Sol.W1SubF32.body (V1.kernel Sol.W1AddF32.u).vec = true := by
  decide
theorem bf16_store : (V1H.kernel Sol.W1Add.u).runs bf16Store (V1H.kernel Sol.W1Add.u).vec = true := by
  decide
theorem bf16_read : (V1H.kernel Sol.W1Add.u).runs bf16Read (V1H.kernel Sol.W1Add.u).vec = true := by
  decide
theorem bf16_sub_as_add : (V1H.kernel Sol.W1Add.u).runs Sol.W1Sub.body (V1H.kernel Sol.W1Add.u).vec = true := by
  decide
end Sol.W1Calib
