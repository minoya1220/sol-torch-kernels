import Sol.Q2NegF32
import Sol.Q2AbsF32
import Sol.Q2CeilF32
import Sol.Q2Exp2F32
import Sol.Q2FloorF32
import Sol.Q2HardsigmoidF32
import Sol.Q2HardswishF32
import Sol.Q2LeakyReluF32
import Sol.Q2ReciprocalF32
import Sol.Q2ReluF32
import Sol.Q2RoundF32
import Sol.Q2RsqrtF32
import Sol.Q2SqrtF32
import Sol.Q2SquareF32
import Sol.Q2TruncF32
import Sol.UnExp2F32
import Sol.UnHardsigmoidF32
import Sol.UnHardswishF32
import Sol.UnLeakyReluF32
import Sol.UnReluF32
import Sol.UnRsqrtF32
import Sol.F32Specs

/-! # Reference computations for the fp32 one-input kernels with two outer dimensions

Lean checks (`rfl`) that the stored value `ut` of neg, abs, square, floor, ceil, trunc, round,
reciprocal and sqrt is the torch fp32 op (`F32Specs`), and that the other six compute the same terms as
the one-outer-dimension kernels (`Un<Op>F32`); those six are not checked against a separate reference. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.Q2Specs
open Sol.F32Specs

theorem neg_ut : Sol.Q2NegF32.ut = negRef := rfl
theorem abs_ut : Sol.Q2AbsF32.ut = absRef := rfl
theorem ceil_ut : Sol.Q2CeilF32.ut = ceilRef := rfl
theorem exp2_ut : Sol.Q2Exp2F32.ut = Sol.UnExp2F32.ut := rfl
theorem floor_ut : Sol.Q2FloorF32.ut = floorRef := rfl
theorem hardsigmoid_ut : Sol.Q2HardsigmoidF32.ut = Sol.UnHardsigmoidF32.ut := rfl
theorem hardswish_ut : Sol.Q2HardswishF32.ut = Sol.UnHardswishF32.ut := rfl
theorem leakyRelu_ut : Sol.Q2LeakyReluF32.ut = Sol.UnLeakyReluF32.ut := rfl
theorem reciprocal_ut : Sol.Q2ReciprocalF32.ut = reciprocalRef := rfl
theorem relu_ut : Sol.Q2ReluF32.ut = Sol.UnReluF32.ut := rfl
theorem round_ut : Sol.Q2RoundF32.ut = roundRef := rfl
theorem rsqrt_ut : Sol.Q2RsqrtF32.ut = Sol.UnRsqrtF32.ut := rfl
theorem sqrt_ut : Sol.Q2SqrtF32.ut = sqrtRef := rfl
theorem square_ut : Sol.Q2SquareF32.ut = squareRef := rfl
theorem trunc_ut : Sol.Q2TruncF32.ut = truncRef := rfl

end Sol.Q2Specs
