import Sol.CmpMxOps
import Sol.Mutate

/-!
# Build calibration for the comparison proofs with the first input contiguous and the second strided (fails by design)

Three checks of `PathsOk` that are false, so this module fails to build: the eq kernel against the
ne comparison; `bodyPack`, the eq kernel with the last byte permute's selector changed
from 0x5410 to 0x1054 (the two halves of the packed word swapped); `bodyTail`, the eq
kernel with the tail's second byte stored one byte too far.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.CmpMxCalib
open Sol.CmpMx

def bodyPack : Stmt := stmt_of% (mutate (include_str "cmp_eq_f32_cs.ptx") 121 "%r47, %r43, %r46, 0x5410U" "%r47, %r43, %r46, 0x1054U") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "cmp_eq_f32_cs.ptx") 157 "[%rd8+1], %rs2" "[%rd8+2], %rs2") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

theorem calib_op : checkRun (runWith Sol.CmpMxBody.eq vecTbl) (N.vecW cNe) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : checkRun (runWith bodyPack vecTbl) (N.vecW cEq) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : checkRun (runWith bodyTail (tailTbl 2)) ((N.tailW cEq).take 2) (N.tailR.take 4) [] [] = true := by
  decide +kernel

end Sol.CmpMxCalib
