import Sol.T16SKernelsBF16
import Sol.Mutate

/-!
# Build calibration for the 16-bit three-input proofs with all inputs strided (fails by design)

Four checks of `PathsOk` that are false, so this module fails to build: the bf16 addcmul kernel
against clamp's value functions; `bodyPack`, the bf16 clamp kernel with the first
output word's two halves swapped; `bodyTail`, the bf16 clamp kernel with the tail's
second element stored one element too far; `bodyThird`, the bf16 clamp kernel with
its third input row read from the second input's pointer.
-/

open PtxSem.Semantics PtxSem.Symbolic Frontend

namespace Sol.T16SCalib
open Sol.T16S

def bodyPack : Stmt := stmt% (mutate (include_str "clamp_bf16_sss.ptx") 219 "%r26, {%rs84, %rs88}" "%r26, {%rs88, %rs84}")
def bodyTail : Stmt := stmt% (mutate (include_str "clamp_bf16_sss.ptx") 289 "[%rd7+2], %rs14" "[%rd7+4], %rs14")
def bodyThird : Stmt := stmt% (mutate (include_str "clamp_bf16_sss.ptx") 75 "%rd3, %rd17, %rd21" "%rd3, %rd16, %rd21")

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem calib_op : (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).runs Sol.S3AddcmulBF16.body (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).vec = true := by
  decide +kernel
theorem calib_pack : (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).runs bodyPack (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).vec = true := by
  decide +kernel
theorem calib_tail : (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).runs bodyTail ((kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).tailP 2) = true := by
  decide +kernel
theorem calib_third : (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).runs bodyThird (kernel Sol.S3ClampBF16.ut Sol.S3ClampBF16.ht).vec = true := by
  decide +kernel

end Sol.T16SCalib
