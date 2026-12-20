import Sol.NxAddF32
import Sol.NxSubF32
import Sol.NxMulF32
import Sol.NxDivF32
import Sol.NxMaximumF32
import Sol.NxMinimumF32
import Sol.SsMaximumF32
import Sol.SsMinimumF32
import Sol.F32Specs

/-! # Reference computations for the fp32 kernels with a strided first input and a contiguous second input

In these kernels' value functions `bt x y` and `vt x y`, `x` is the second (contiguous) input's element
and `y` the first (strided) input's (`F32NTheorem.lean`). Lean checks (`rfl`) that for add, sub, mul and
div both are the torch fp32 op (`F32Specs`) on (first input, second input), that is `swap ref`. maximum
and minimum are checked to compute the both-strided kernels' select (`SsMaximumF32`, `SsMinimumF32`) on
(first input, second input) in both windows; they are not checked against a separate reference. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.NxSpecs
open Sol.F32Specs

def swap (f : SymTerm → SymTerm → SymTerm) (x y : SymTerm) : SymTerm := f y x

theorem add_bt : Sol.NxAddF32.bt = swap addRef := rfl
theorem add_vt : Sol.NxAddF32.vt = swap addRef := rfl
theorem sub_bt : Sol.NxSubF32.bt = swap subRef := rfl
theorem sub_vt : Sol.NxSubF32.vt = swap subRef := rfl
theorem mul_bt : Sol.NxMulF32.bt = swap mulRef := rfl
theorem mul_vt : Sol.NxMulF32.vt = swap mulRef := rfl
theorem div_bt : Sol.NxDivF32.bt = swap divRef := rfl
theorem div_vt : Sol.NxDivF32.vt = swap divRef := rfl
theorem maximum_bt : Sol.NxMaximumF32.bt = swap Sol.SsMaximumF32.bt := rfl
theorem maximum_vt : Sol.NxMaximumF32.vt = swap Sol.SsMaximumF32.bt := rfl
theorem minimum_bt : Sol.NxMinimumF32.bt = swap Sol.SsMinimumF32.bt := rfl
theorem minimum_vt : Sol.NxMinimumF32.vt = swap Sol.SsMinimumF32.bt := rfl

end Sol.NxSpecs
