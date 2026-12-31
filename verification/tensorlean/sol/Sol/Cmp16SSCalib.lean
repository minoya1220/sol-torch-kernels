import Sol.Cmp16SSOps
import Sol.Mutate

/-!
# Build calibration for the 16-bit comparison proofs with both inputs strided (fails by design)

Three checks of `PathsOk` that are false, so this module fails to build: the bf16 eq kernel against
the ne comparison; `bodyPack`, the bf16 eq kernel with the first word's last byte
permute selector changed from 0x5410 to 0x1054 (the word's halves swapped); `bodyTail`,
the bf16 eq kernel with the tail's second byte stored one byte too far.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.Cmp16SSCalib
open Sol.Cmp16SS

def bodyPack : Stmt := stmt_of% (mutate (include_str "cmp_eq_bf16_ss.ptx") 138 "%r28, %r24, %r27, 0x5410U" "%r28, %r24, %r27, 0x1054U") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "cmp_eq_bf16_ss.ptx") 187 "[%rd6+1], %rs6" "[%rd6+2], %rs6") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : (kernel cNe).runs Sol.Cmp16SSBody.eq (kernel cNe).vec = true := by
  decide +kernel
theorem calib_pack : (kernel cEq).runs bodyPack (kernel cEq).vec = true := by
  decide +kernel
theorem calib_tail : (kernel cEq).runs bodyTail ((kernel cEq).tailP 2) = true := by
  decide +kernel

end Sol.Cmp16SSCalib
