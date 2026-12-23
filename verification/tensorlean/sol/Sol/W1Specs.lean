import Sol.W1AddF32
import Sol.W1SubF32
import Sol.W1MulF32
import Sol.W1DivF32
import Sol.W1Add
import Sol.W1Sub
import Sol.W1Mul
import Sol.W1Div
import Sol.W1AddF16
import Sol.W1SubF16
import Sol.W1MulF16
import Sol.W1DivF16
import Sol.W1NegF32
import Sol.W1AbsF32
import Sol.W1SquareF32
import Sol.W1FloorF32
import Sol.W1CeilF32
import Sol.W1TruncF32
import Sol.W1RoundF32
import Sol.W1ReciprocalF32
import Sol.W1SqrtF32
import Sol.W1RsqrtF32
import Sol.W1Exp2F32
import Sol.W1HardsigmoidF32
import Sol.W1HardswishF32
import Sol.W1ReluF32
import Sol.W1LeakyReluF32
import Sol.UnRsqrtF32
import Sol.UnExp2F32
import Sol.UnHardsigmoidF32
import Sol.UnHardswishF32
import Sol.UnReluF32
import Sol.UnLeakyReluF32
import Sol.F32Specs
import Sol.EwSpecs
import Sol.SpecsF16

/-! # Reference computations for the vector-width-1 kernels

For add, sub, mul and div in fp32, bf16 and fp16, Lean checks (`rfl`) that the stored value `u` is the
op's reference (`F32Specs`, `EwSpecs`, `SpecsF16`): the same terms as for the contiguous kernels'
single elements. maximum and minimum are not checked against a separate reference.

For the one-input fp32 kernels, neg, abs, square, floor, ceil, trunc, round, reciprocal and sqrt store
exactly their `F32Specs` reference. rsqrt, exp2, hardsigmoid, hardswish, relu and leaky_relu have no
separate reference; for them Lean checks only that the width-1 kernel stores the same term as the
width-4 kernel's single element (`ut`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.W1Specs

theorem add_f32 : Sol.W1AddF32.u = Sol.F32Specs.addRef := rfl
theorem sub_f32 : Sol.W1SubF32.u = Sol.F32Specs.subRef := rfl
theorem mul_f32 : Sol.W1MulF32.u = Sol.F32Specs.mulRef := rfl
theorem div_f32 : Sol.W1DivF32.u = Sol.F32Specs.divRef := rfl
theorem add_bf16 : Sol.W1Add.u = Sol.EwSpecs.addRef := rfl
theorem sub_bf16 : Sol.W1Sub.u = Sol.EwSpecs.subRef := rfl
theorem mul_bf16 : Sol.W1Mul.u = Sol.EwSpecs.mulRef := rfl
theorem div_bf16 : Sol.W1Div.u = Sol.EwSpecs.divRef := rfl
theorem add_f16 : Sol.W1AddF16.u = Sol.SpecsF16.addRef := rfl
theorem sub_f16 : Sol.W1SubF16.u = Sol.SpecsF16.subRef := rfl
theorem mul_f16 : Sol.W1MulF16.u = Sol.SpecsF16.mulRef := rfl
theorem div_f16 : Sol.W1DivF16.u = Sol.SpecsF16.divRef := rfl

theorem neg_f32 : Sol.W1NegF32.u = Sol.F32Specs.negRef := rfl
theorem abs_f32 : Sol.W1AbsF32.u = Sol.F32Specs.absRef := rfl
theorem square_f32 : Sol.W1SquareF32.u = Sol.F32Specs.squareRef := rfl
theorem floor_f32 : Sol.W1FloorF32.u = Sol.F32Specs.floorRef := rfl
theorem ceil_f32 : Sol.W1CeilF32.u = Sol.F32Specs.ceilRef := rfl
theorem trunc_f32 : Sol.W1TruncF32.u = Sol.F32Specs.truncRef := rfl
theorem round_f32 : Sol.W1RoundF32.u = Sol.F32Specs.roundRef := rfl
theorem reciprocal_f32 : Sol.W1ReciprocalF32.u = Sol.F32Specs.reciprocalRef := rfl
theorem sqrt_f32 : Sol.W1SqrtF32.u = Sol.F32Specs.sqrtRef := rfl
theorem rsqrt_f32_same_as_v4 : Sol.W1RsqrtF32.u = Sol.UnRsqrtF32.ut := rfl
theorem exp2_f32_same_as_v4 : Sol.W1Exp2F32.u = Sol.UnExp2F32.ut := rfl
theorem hardsigmoid_f32_same_as_v4 : Sol.W1HardsigmoidF32.u = Sol.UnHardsigmoidF32.ut := rfl
theorem hardswish_f32_same_as_v4 : Sol.W1HardswishF32.u = Sol.UnHardswishF32.ut := rfl
theorem relu_f32_same_as_v4 : Sol.W1ReluF32.u = Sol.UnReluF32.ut := rfl
theorem leaky_relu_f32_same_as_v4 : Sol.W1LeakyReluF32.u = Sol.UnLeakyReluF32.ut := rfl

end Sol.W1Specs
