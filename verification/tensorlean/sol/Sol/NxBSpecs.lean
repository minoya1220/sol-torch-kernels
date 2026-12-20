import Sol.NxAdd
import Sol.NxSub
import Sol.NxMul
import Sol.NxDiv
import Sol.NxAddF16
import Sol.NxSubF16
import Sol.NxMulF16
import Sol.NxDivF16
import Sol.EwSpecs
import Sol.SpecsF16
import Sol.SsBSpecs

/-! # Reference computations for the bf16 and fp16 two-input kernels with a strided first input and a contiguous second input

In these kernels' value functions `bt x y` and `vt c y z`, `x` and the cell `c` are the second
(contiguous) input's, and `y`, `z` the first (strided) input's elements (`B16NTheorem.lean`). Lean checks
(`rfl`) that the value stored for one output element (`bt`, tail windows) is the reference from
`EwSpecs` (bf16) or `SpecsF16` (fp16) on (first input, second input), that is `swap ref`; and that each
32-bit store of a full window is `nxPair r`: `r y (lo c)` in the low half and `r z (hi c)` in the high
half, the op on (first input, second input) for each half. For div the two fp32 quotients are rounded
together by one `cvt.rn.bf16x2.f32` (or `.f16x2`), checked against `nxVia`; that this equals two separate
roundings is that instruction's semantics in TensorLean, not proved here. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.NxBSpecs

def swap (f : SymTerm → SymTerm → SymTerm) (x y : SymTerm) : SymTerm := f y x

/-- `pack(r(y, lo c), r(z, hi c))`: the op on (first input's element, second input's half) for each half. -/
def nxPair (r : SymTerm → SymTerm → SymTerm) (c y z : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r y (.app1 (.lo .b32) c)) (r z (.app1 (.hi .b32) c))

/-- The fp32 results of `r` on `(y, lo c)` and `(z, hi c)` rounded together into one 32-bit cell of
type `ty`, `(y, lo c)`'s in the low half. -/
def nxVia (ty : FTy) (r : SymTerm → SymTerm → SymTerm) (c y z : SymTerm) : SymTerm :=
  .app2 (.cvtPack ty) (Sol.SsBSpecs.inner2 r z (.app1 (.hi .b32) c)) (Sol.SsBSpecs.inner2 r y (.app1 (.lo .b32) c))

theorem add_bt : Sol.NxAdd.bt = swap Sol.EwSpecs.addRef := rfl
theorem sub_bt : Sol.NxSub.bt = swap Sol.EwSpecs.subRef := rfl
theorem mul_bt : Sol.NxMul.bt = swap Sol.EwSpecs.mulRef := rfl
theorem div_bt : Sol.NxDiv.bt = swap Sol.EwSpecs.divRef := rfl
theorem add_bt_f16 : Sol.NxAddF16.bt = swap Sol.SpecsF16.addRef := rfl
theorem sub_bt_f16 : Sol.NxSubF16.bt = swap Sol.SpecsF16.subRef := rfl
theorem mul_bt_f16 : Sol.NxMulF16.bt = swap Sol.SpecsF16.mulRef := rfl
theorem div_bt_f16 : Sol.NxDivF16.bt = swap Sol.SpecsF16.divRef := rfl
theorem add_vt : Sol.NxAdd.vt = nxPair Sol.EwSpecs.addRef := rfl
theorem sub_vt : Sol.NxSub.vt = nxPair Sol.EwSpecs.subRef := rfl
theorem mul_vt : Sol.NxMul.vt = nxPair Sol.EwSpecs.mulRef := rfl
theorem div_vt : Sol.NxDiv.vt = nxVia .bf16x2 Sol.EwSpecs.divRef := rfl
theorem add_vt_f16 : Sol.NxAddF16.vt = nxPair Sol.SpecsF16.addRef := rfl
theorem sub_vt_f16 : Sol.NxSubF16.vt = nxPair Sol.SpecsF16.subRef := rfl
theorem mul_vt_f16 : Sol.NxMulF16.vt = nxPair Sol.SpecsF16.mulRef := rfl
theorem div_vt_f16 : Sol.NxDivF16.vt = nxVia .f16x2 Sol.SpecsF16.divRef := rfl

end Sol.NxBSpecs
