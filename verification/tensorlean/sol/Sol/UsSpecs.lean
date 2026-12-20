import Sol.UsNegF32
import Sol.UsAbsF32
import Sol.UsSquareF32
import Sol.UsFloorF32
import Sol.UsCeilF32
import Sol.UsTruncF32
import Sol.UsRoundF32
import Sol.UsReciprocalF32
import Sol.UsSqrtF32
import Sol.UsRsqrtF32
import Sol.UsExp2F32
import Sol.UsHardsigmoidF32
import Sol.UsHardswishF32
import Sol.UsReluF32
import Sol.UsLeakyReluF32
import Sol.UnRsqrtF32
import Sol.UnExp2F32
import Sol.UnHardsigmoidF32
import Sol.UnHardswishF32
import Sol.UnReluF32
import Sol.UnLeakyReluF32
import Sol.F32Specs

/-! # Reference computations for the strided one-input fp32 kernels

neg, abs, square, floor, ceil, trunc, round, reciprocal and sqrt store exactly their `F32Specs`
reference (`rfl`). rsqrt, exp2, hardsigmoid, hardswish, relu and leaky_relu have no separate reference;
Lean checks that the strided kernel stores the same term as the contiguous kernel. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UsSpecs

theorem neg_f32 : Sol.UsNegF32.ut = Sol.F32Specs.negRef := rfl
theorem abs_f32 : Sol.UsAbsF32.ut = Sol.F32Specs.absRef := rfl
theorem square_f32 : Sol.UsSquareF32.ut = Sol.F32Specs.squareRef := rfl
theorem floor_f32 : Sol.UsFloorF32.ut = Sol.F32Specs.floorRef := rfl
theorem ceil_f32 : Sol.UsCeilF32.ut = Sol.F32Specs.ceilRef := rfl
theorem trunc_f32 : Sol.UsTruncF32.ut = Sol.F32Specs.truncRef := rfl
theorem round_f32 : Sol.UsRoundF32.ut = Sol.F32Specs.roundRef := rfl
theorem reciprocal_f32 : Sol.UsReciprocalF32.ut = Sol.F32Specs.reciprocalRef := rfl
theorem sqrt_f32 : Sol.UsSqrtF32.ut = Sol.F32Specs.sqrtRef := rfl
theorem rsqrt_same : Sol.UsRsqrtF32.ut = Sol.UnRsqrtF32.ut := rfl
theorem exp2_same : Sol.UsExp2F32.ut = Sol.UnExp2F32.ut := rfl
theorem hardsigmoid_same : Sol.UsHardsigmoidF32.ut = Sol.UnHardsigmoidF32.ut := rfl
theorem hardswish_same : Sol.UsHardswishF32.ut = Sol.UnHardswishF32.ut := rfl
theorem relu_same : Sol.UsReluF32.ut = Sol.UnReluF32.ut := rfl
theorem leaky_relu_same : Sol.UsLeakyReluF32.ut = Sol.UnLeakyReluF32.ut := rfl

end Sol.UsSpecs
