import Sol.S3ClampF32
import Sol.S3AddcmulF32
import Sol.S3AddcdivF32
import Sol.TernClampF32
import Sol.TernAddcmulF32
import Sol.F32Specs

/-! # Reference computations for the fp32 three-input kernels with all inputs strided

addcdiv stores exactly its `F32Specs` reference (`rfl`). clamp and addcmul have no separate reference;
Lean checks that the strided kernel stores the same term as the contiguous kernel. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.S3Specs

theorem addcdiv_f32 : Sol.S3AddcdivF32.tt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_same : Sol.S3ClampF32.tt = Sol.TernClampF32.ut := rfl
theorem addcmul_same : Sol.S3AddcmulF32.tt = Sol.TernAddcmulF32.ut := rfl

end Sol.S3Specs
