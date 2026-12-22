import Sol.CmpNxOps

/-!
# Build calibration for the comparison proofs with the first input strided and the second contiguous (fails by design)

Three checks of `PathsOk` that are false, so this module fails to build: the eq kernel against the
ne comparison; `cmp_eq_sc_mut_pack.ptx`, the eq kernel with the last byte permute's selector changed
from 0x5410 to 0x1054 (the two halves of the packed word swapped); `cmp_eq_sc_mut_tail.ptx`, the eq
kernel with the tail's second byte stored one byte too far.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.CmpNxCalib
open Sol.CmpNx

def bodyPack : Stmt := stmt_of% (include_str "cmp_eq_sc_mut_pack.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"
def bodyTail : Stmt := stmt_of% (include_str "cmp_eq_sc_mut_tail.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptri8gmem____Int32_Int32Int32Int32_Int32Int32_0"

set_option maxRecDepth 100000

theorem calib_op : checkRun (runWith Sol.CmpNxBody.eq vecTbl) (N.vecW cNe) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_pack : checkRun (runWith bodyPack vecTbl) (N.vecW cEq) N.vecR N.vecB N.vecG = true := by
  decide +kernel
theorem calib_tail : checkRun (runWith bodyTail (tailTbl 2)) ((N.tailW cEq).take 2) (N.tailR.take 4) [] [] = true := by
  decide +kernel

end Sol.CmpNxCalib
