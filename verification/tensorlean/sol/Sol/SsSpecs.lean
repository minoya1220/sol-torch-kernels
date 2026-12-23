import Sol.SsAddF32
import Sol.SsSubF32
import Sol.SsMulF32
import Sol.SsDivF32
import Sol.SsMaximumF32
import Sol.SsMinimumF32
import Sol.EwMaximumF32
import Sol.EwMinimumF32
import Sol.F32Specs

/-! # Reference computations for the fp32 two-input kernels with both inputs strided

add, sub, mul and div store exactly their `F32Specs` reference (`rfl`). maximum and minimum have no
separate reference; Lean checks that the strided kernel stores the same term as the contiguous kernel
(the compare-and-select read off it). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.SsSpecs

theorem add_f32 : Sol.SsAddF32.bt = Sol.F32Specs.addRef := rfl
theorem sub_f32 : Sol.SsSubF32.bt = Sol.F32Specs.subRef := rfl
theorem mul_f32 : Sol.SsMulF32.bt = Sol.F32Specs.mulRef := rfl
theorem div_f32 : Sol.SsDivF32.bt = Sol.F32Specs.divRef := rfl
theorem maximum_same : Sol.SsMaximumF32.bt = Sol.EwMaximumF32.ut := rfl
theorem minimum_same : Sol.SsMinimumF32.bt = Sol.EwMinimumF32.ut := rfl

end Sol.SsSpecs
