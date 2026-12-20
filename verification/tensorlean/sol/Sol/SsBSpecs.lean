import Sol.SsAdd
import Sol.SsAddF16
import Sol.SsSub
import Sol.SsSubF16
import Sol.SsMul
import Sol.SsMulF16
import Sol.SsDiv
import Sol.SsDivF16
import Sol.EwSpecs
import Sol.SpecsF16

/-! # Reference computations for the bf16 and fp16 two-input kernels with both inputs strided

The value stored for one output element (`bt`, tail windows) is exactly the reference: one bf16 or fp16
operation for add, sub and mul, torch's fp32 steps for div. In a full window each 32-bit store holds two
results (`qt`): for add, sub and mul the reference on each pair of elements, packed; for div the same
fp32 quotient on each pair, with the two fp32 results rounded together by one `cvt.rn.bf16x2.f32` (or
`.f16x2`). That this equals two separate roundings is that instruction's semantics in TensorLean, not
proved here (as for the contiguous kernels). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.SsBSpecs

/-- `r x y` with its outermost operation removed: for div, the fp32 quotient before it is rounded back. -/
def inner2 (r : SymTerm → SymTerm → SymTerm) (x y : SymTerm) : SymTerm :=
  match r x y with
  | .app1 _ t => t
  | t => t

/-- Two results packed into one 32-bit cell, `r x y` in the low half. -/
def quadPack (r : SymTerm → SymTerm → SymTerm) (x y z w : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r x y) (r z w)

/-- The fp32 results for `(x, y)` and `(z, w)` rounded together into one 32-bit cell of type `ty`,
`(x, y)`'s in the low half. -/
def quadVia (ty : FTy) (r : SymTerm → SymTerm → SymTerm) (x y z w : SymTerm) : SymTerm :=
  .app2 (.cvtPack ty) (inner2 r z w) (inner2 r x y)

theorem add_bf16 : Sol.SsAdd.bt = Sol.EwSpecs.addRef := rfl
theorem add_f16 : Sol.SsAddF16.bt = Sol.SpecsF16.addRef := rfl
theorem sub_bf16 : Sol.SsSub.bt = Sol.EwSpecs.subRef := rfl
theorem sub_f16 : Sol.SsSubF16.bt = Sol.SpecsF16.subRef := rfl
theorem mul_bf16 : Sol.SsMul.bt = Sol.EwSpecs.mulRef := rfl
theorem mul_f16 : Sol.SsMulF16.bt = Sol.SpecsF16.mulRef := rfl
theorem div_bf16 : Sol.SsDiv.bt = Sol.EwSpecs.divRef := rfl
theorem div_f16 : Sol.SsDivF16.bt = Sol.SpecsF16.divRef := rfl
theorem add_bf16_qt : Sol.SsAdd.qt = quadPack Sol.EwSpecs.addRef := rfl
theorem add_f16_qt : Sol.SsAddF16.qt = quadPack Sol.SpecsF16.addRef := rfl
theorem sub_bf16_qt : Sol.SsSub.qt = quadPack Sol.EwSpecs.subRef := rfl
theorem sub_f16_qt : Sol.SsSubF16.qt = quadPack Sol.SpecsF16.subRef := rfl
theorem mul_bf16_qt : Sol.SsMul.qt = quadPack Sol.EwSpecs.mulRef := rfl
theorem mul_f16_qt : Sol.SsMulF16.qt = quadPack Sol.SpecsF16.mulRef := rfl
theorem div_bf16_qt : Sol.SsDiv.qt = quadVia .bf16x2 Sol.EwSpecs.divRef := rfl
theorem div_f16_qt : Sol.SsDivF16.qt = quadVia .f16x2 Sol.SpecsF16.divRef := rfl

end Sol.SsBSpecs
