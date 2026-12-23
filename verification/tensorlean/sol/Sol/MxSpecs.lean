import Sol.MxAddF32
import Sol.MxSubF32
import Sol.MxMulF32
import Sol.MxDivF32
import Sol.MxMaximumF32
import Sol.MxMinimumF32
import Sol.SsMaximumF32
import Sol.SsMinimumF32
import Sol.F32Specs
import Sol.F32Comm

/-! # Reference computations for the fp32 kernels with a contiguous first input and a strided second input

Lean checks (`rfl`) that the tail value `bt` of add, sub, mul and div is the torch fp32 op
(`F32Specs`) on (first input, second input), and that the full-window value `vt` is the same op, with
the operands in the other order for add and mul (the compiler's choice). `add_vt_val` and `mul_vt_val`
then use `F32Comm` to show the full-window value equals the reference's value, for every valuation and
initial memory. maximum and minimum are checked to compute the same terms as the both-strided kernels
(`SsMaximumF32`, `SsMinimumF32`) in both windows; they are not checked against a separate reference. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.MxSpecs
open Sol.F32Specs

def swap (f : SymTerm → SymTerm → SymTerm) (x y : SymTerm) : SymTerm := f y x

theorem add_bt : Sol.MxAddF32.bt = addRef := rfl
theorem add_vt : Sol.MxAddF32.vt = swap addRef := rfl
theorem mul_bt : Sol.MxMulF32.bt = mulRef := rfl
theorem mul_vt : Sol.MxMulF32.vt = swap mulRef := rfl
theorem sub_bt : Sol.MxSubF32.bt = subRef := rfl
theorem sub_vt : Sol.MxSubF32.vt = subRef := rfl
theorem div_bt : Sol.MxDivF32.bt = divRef := rfl
theorem div_vt : Sol.MxDivF32.vt = divRef := rfl
theorem maximum_bt : Sol.MxMaximumF32.bt = Sol.SsMaximumF32.bt := rfl
theorem maximum_vt : Sol.MxMaximumF32.vt = Sol.SsMaximumF32.bt := rfl
theorem minimum_bt : Sol.MxMinimumF32.bt = Sol.SsMinimumF32.bt := rfl
theorem minimum_vt : Sol.MxMinimumF32.vt = Sol.SsMinimumF32.bt := rfl

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The full-window value of add equals the torch reference `a + b`. -/
theorem add_vt_val (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (A B : SymTerm) :
    (Sol.MxAddF32.vt A B).evalVal env M0 = (addRef A B).evalVal env M0 :=
  Sol.F32Comm.addRef_comm env M0 B A

/-- The full-window value of mul equals the torch reference `a * b`. -/
theorem mul_vt_val (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (A B : SymTerm) :
    (Sol.MxMulF32.vt A B).evalVal env M0 = (mulRef A B).evalVal env M0 :=
  Sol.F32Comm.mulRef_comm env M0 B A

end Sol.MxSpecs
#print axioms Sol.MxSpecs.add_vt_val
#print axioms Sol.MxSpecs.mul_vt_val
