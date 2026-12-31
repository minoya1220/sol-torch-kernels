import Sol.Cmp16BOps
import Sol.Mutate

/-!
# Build calibration for the 16-bit comparison proofs with the second input broadcast (fails by design)

Three checks of `PathsOk` that are false, so this module fails to build: the bf16 eq kernel against
the ne comparison; `bodyPack`, the bf16 eq kernel with the first word's last byte
permute selector changed from 0x5410 to 0x1054 (the word's halves swapped); `bodyTail`,
the bf16 eq kernel with the tail's second byte stored one byte too far.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.Cmp16BCalib
open Sol.Cmp16B

def bodyPack : Stmt := stmt_of% (mutate (include_str "cmp_eq_bf16_bc10.ptx") 120 "%r26, %r22, %r25, 0x5410U" "%r26, %r22, %r25, 0x1054U") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "cmp_eq_bf16_bc10.ptx") 155 "[%rd8+1], %rs6" "[%rd8+2], %rs6") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

theorem calib_op : checkRun (runWith Sol.Cmp16BBody.eq vecTbl) (N.vecW cNe) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : checkRun (runWith bodyPack vecTbl) (N.vecW cEq) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : checkRun (runWith bodyTail (tailTbl 2)) ((N.tailW cEq).take 2) (N.tailR.take 4) [] [] = true := by
  decide +kernel

end Sol.Cmp16BCalib
