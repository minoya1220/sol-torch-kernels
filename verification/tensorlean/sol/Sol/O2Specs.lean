import Sol.O2AddF32
import Sol.O2SubF32
import Sol.O2MulF32
import Sol.O2DivF32
import Sol.O2MaximumF32
import Sol.O2MinimumF32
import Sol.EwMaximumF32
import Sol.EwMinimumF32
import Sol.F32Specs

/-! # Reference computations for the fp32 two-input kernels with two outer dimensions

Lean checks (`rfl`) that the stored value `ut` of add, sub, mul and div is the torch fp32 op
(`F32Specs`), and that maximum and minimum compute the same terms as the one-outer-dimension kernels
(`EwMaximumF32`, `EwMinimumF32`); those two are not checked against a separate reference. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.O2Specs
open Sol.F32Specs

theorem add_ut : Sol.O2AddF32.ut = addRef := rfl
theorem sub_ut : Sol.O2SubF32.ut = subRef := rfl
theorem mul_ut : Sol.O2MulF32.ut = mulRef := rfl
theorem div_ut : Sol.O2DivF32.ut = divRef := rfl
theorem maximum_ut : Sol.O2MaximumF32.ut = Sol.EwMaximumF32.ut := rfl
theorem minimum_ut : Sol.O2MinimumF32.ut = Sol.EwMinimumF32.ut := rfl

end Sol.O2Specs
