import Sol.W1Neg
import Sol.W1NegF16
import Sol.W1Abs
import Sol.W1AbsF16
import Sol.W1Square
import Sol.W1SquareF16
import Sol.W1Floor
import Sol.W1FloorF16
import Sol.W1Ceil
import Sol.W1CeilF16
import Sol.W1Trunc
import Sol.W1TruncF16
import Sol.W1Round
import Sol.W1RoundF16
import Sol.W1Reciprocal
import Sol.W1ReciprocalF16
import Sol.W1Sqrt
import Sol.W1SqrtF16
import Sol.W1Rsqrt
import Sol.W1RsqrtF16
import Sol.W1Exp2
import Sol.W1Exp2F16
import Sol.W1Hardsigmoid
import Sol.W1HardsigmoidF16
import Sol.W1Hardswish
import Sol.W1HardswishF16
import Sol.W1Relu
import Sol.W1ReluF16
import Sol.W1LeakyRelu
import Sol.W1LeakyReluF16
import Sol.UnRsqrt
import Sol.UnRsqrtF16
import Sol.UnExp2
import Sol.UnExp2F16
import Sol.UnHardsigmoid
import Sol.UnHardsigmoidF16
import Sol.UnHardswish
import Sol.UnHardswishF16
import Sol.UnSpecs
import Sol.SpecsF16

/-! # Reference computations for the vector-width-1 one-input bf16 and fp16 kernels

neg, floor, ceil, trunc and square store their reference op exactly (one bf16 or fp16 instruction, as
for the width-8 kernels). abs, round, reciprocal and sqrt store torch's fp32 steps (widen, correctly
rounded fp32 op, round back) for every element: a width-1 kernel rounds each element by itself, so the
paired rounding instruction that the width-8 kernels use does not appear. rsqrt, exp2, hardsigmoid and
hardswish have no separate reference; Lean checks only that the width-1 kernel stores the same term as
the width-8 kernel's single element. relu and leaky_relu (proved only in this build for 16-bit types)
store the compare-and-select shown in each instance's `u`. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.W1USpecs

theorem neg_bf16 : Sol.W1Neg.u = Sol.UnSpecs.negRef := rfl
theorem neg_f16 : Sol.W1NegF16.u = Sol.SpecsF16.negRef := rfl
theorem abs_bf16 : Sol.W1Abs.u = Sol.UnSpecs.absRef := rfl
theorem abs_f16 : Sol.W1AbsF16.u = Sol.SpecsF16.absRef := rfl
theorem square_bf16 : Sol.W1Square.u = Sol.UnSpecs.squareRef := rfl
theorem square_f16 : Sol.W1SquareF16.u = Sol.SpecsF16.squareRef := rfl
theorem floor_bf16 : Sol.W1Floor.u = Sol.UnSpecs.floorRef := rfl
theorem floor_f16 : Sol.W1FloorF16.u = Sol.SpecsF16.floorRef := rfl
theorem ceil_bf16 : Sol.W1Ceil.u = Sol.UnSpecs.ceilRef := rfl
theorem ceil_f16 : Sol.W1CeilF16.u = Sol.SpecsF16.ceilRef := rfl
theorem trunc_bf16 : Sol.W1Trunc.u = Sol.UnSpecs.truncRef := rfl
theorem trunc_f16 : Sol.W1TruncF16.u = Sol.SpecsF16.truncRef := rfl
theorem round_bf16 : Sol.W1Round.u = Sol.UnSpecs.roundRef := rfl
theorem round_f16 : Sol.W1RoundF16.u = Sol.SpecsF16.roundRef := rfl
theorem reciprocal_bf16 : Sol.W1Reciprocal.u = Sol.UnSpecs.reciprocalRef := rfl
theorem reciprocal_f16 : Sol.W1ReciprocalF16.u = Sol.SpecsF16.reciprocalRef := rfl
theorem sqrt_bf16 : Sol.W1Sqrt.u = Sol.UnSpecs.sqrtRef := rfl
theorem sqrt_f16 : Sol.W1SqrtF16.u = Sol.SpecsF16.sqrtRef := rfl
theorem rsqrt_bf16_same_as_v8 : Sol.W1Rsqrt.u = Sol.UnRsqrt.ut := rfl
theorem rsqrt_f16_same_as_v8 : Sol.W1RsqrtF16.u = Sol.UnRsqrtF16.ut := rfl
theorem exp2_bf16_same_as_v8 : Sol.W1Exp2.u = Sol.UnExp2.ut := rfl
theorem exp2_f16_same_as_v8 : Sol.W1Exp2F16.u = Sol.UnExp2F16.ut := rfl
theorem hardsigmoid_bf16_same_as_v8 : Sol.W1Hardsigmoid.u = Sol.UnHardsigmoid.ut := rfl
theorem hardsigmoid_f16_same_as_v8 : Sol.W1HardsigmoidF16.u = Sol.UnHardsigmoidF16.ut := rfl
theorem hardswish_bf16_same_as_v8 : Sol.W1Hardswish.u = Sol.UnHardswish.ut := rfl
theorem hardswish_f16_same_as_v8 : Sol.W1HardswishF16.u = Sol.UnHardswishF16.ut := rfl

end Sol.W1USpecs
