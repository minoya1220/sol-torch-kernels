import Sol.TernClampBF16
import Sol.TernAddcmulBF16
import Sol.Mutate

/-!
# Build calibration for the 16-bit three-input proofs (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build: the bf16 addcmul kernel
against clamp's value functions; `bodyPack`, the bf16 clamp kernel with the first
output word's two halves swapped; `bodyTail`, the bf16 clamp kernel with the tail's
second element stored one element too far; `bodyThird`, the bf16 clamp kernel with
its third input row read from the second input's pointer.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.T16Calib
open Sol.T16

def bodyPack : Stmt := stmt_of% (mutate (include_str "clamp_bf16.ptx") 228 "%r25, {%rs102, %rs106}" "%r25, {%rs106, %rs102}") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "clamp_bf16.ptx") 274 "[%rd13+2], %rs30" "[%rd13+4], %rs30") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
def bodyThird : Stmt := stmt_of% (mutate (include_str "clamp_bf16.ptx") 69 "%rd3, %rd16, %rd20" "%rd3, %rd15, %rd20") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).runs Sol.TernAddcmulBF16.body (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).vec = true := by
  decide +kernel
theorem calib_pack : (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).runs bodyPack (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).vec = true := by
  decide +kernel
theorem calib_tail : (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).runs bodyTail ((kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).tailP 2) = true := by
  decide +kernel
theorem calib_third : (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).runs bodyThird (kernel Sol.TernClampBF16.ut Sol.TernClampBF16.vt).vec = true := by
  decide +kernel

end Sol.T16Calib
