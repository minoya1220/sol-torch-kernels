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
import Sol.F32Specs
import Sol.EwSpecs
import Sol.SpecsF16

/-! # Reference computations for the vector-width-1 kernels

For add, sub, mul and div in fp32, bf16 and fp16, Lean checks (`rfl`) that the stored value `u` is the
op's reference (`F32Specs`, `EwSpecs`, `SpecsF16`): the same terms as for the contiguous kernels'
single elements. maximum and minimum are not checked against a separate reference. -/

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

end Sol.W1Specs
