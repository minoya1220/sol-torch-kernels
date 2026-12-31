import Sol.CmpOps
import Sol.Mutate

/-!
# Build calibration for the comparison proofs (fails by design)

Three checks of `PathsOk` that are false, so this module fails to build: the eq kernel against the
ne comparison; `bodyPack`, the eq kernel with the last byte permute's selector changed
from 0x5410 to 0x1054 (the two halves of the packed word swapped); `bodyTail`, the eq
kernel with the tail's second byte stored one byte too far.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.CmpCalib
open Sol.Cmp

def bodyPack : Stmt := stmt_of% (mutate (include_str "cmp_eq_f32.ptx") 123 "%r50, %r46, %r49, 0x5410U" "%r50, %r46, %r49, 0x1054U") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bodyTail : Stmt := stmt_of% (mutate (include_str "cmp_eq_f32.ptx") 152 "[%rd10+1], %rs2" "[%rd10+2], %rs2") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

theorem calib_op : checkRun (runWith Sol.CmpBody.eq vecTbl) (N.vecW cNe) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : checkRun (runWith bodyPack vecTbl) (N.vecW cEq) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : checkRun (runWith bodyTail (tailTbl 2)) ((N.tailW cEq).take 2) (N.tailR.take 4) [] [] = true := by
  decide +kernel

end Sol.CmpCalib
