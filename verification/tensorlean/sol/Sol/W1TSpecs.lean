import Sol.W1ClampF32
import Sol.W1AddcmulF32
import Sol.W1AddcdivF32
import Sol.W1LerpF32
import Sol.TernClampF32
import Sol.TernAddcmulF32
import Sol.TernLerpF32
import Sol.F32Specs

/-! # Reference computations for the vector-width-1 three-input fp32 kernels

addcdiv stores torch's two fp32 steps (`F32Specs.addcdivRef`: the correctly rounded quotient, then the
correctly rounded sum). clamp, addcmul and lerp have no separate reference; Lean checks that the
width-1 kernel stores the same term as the width-4 kernel's single element (the compare-and-select,
the fused multiply-add, and torch's two-branch lerp formula). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.W1TSpecs

theorem addcdiv_f32 : Sol.W1AddcdivF32.u = Sol.F32Specs.addcdivRef := rfl
theorem clamp_f32_same_as_v4 : Sol.W1ClampF32.u = Sol.TernClampF32.ut := rfl
theorem addcmul_f32_same_as_v4 : Sol.W1AddcmulF32.u = Sol.TernAddcmulF32.ut := rfl
theorem lerp_f32_same_as_v4 : Sol.W1LerpF32.u = Sol.TernLerpF32.ut := rfl

end Sol.W1TSpecs
