import Sol.EwAddF32
import Sol.EwSubF32
import Sol.EwMulF32
import Sol.EwDivF32
import Sol.UnNegF32
import Sol.UnAbsF32
import Sol.UnSquareF32
import Sol.UnFloorF32
import Sol.UnCeilF32
import Sol.UnTruncF32
import Sol.UnRoundF32
import Sol.UnReciprocalF32
import Sol.UnSqrtF32
import Sol.TernAddcdivF32
import Sol.UnSpecs

/-! # Reference computations for the fp32 ops whose value is checked

For fp32 tensors PyTorch computes each of these ops as one correctly rounded fp32 operation (or, for
neg and abs, the exact sign operation; for floor, ceil, trunc and round, rounding to an integer toward
−∞, +∞, zero, or to nearest even). Each `*Ref` writes that operation by hand in TensorLean's terms,
separately from what the generator reads off the kernel, and Lean checks (`rfl`) that the value each
kernel stores for one element (`ut`) is exactly it.

addcdiv (default `value = 1`) is torch's two fp32 steps: the correctly rounded quotient, then the
correctly rounded sum.

Not checked against a separate reference: maximum, minimum, relu, leaky_relu and clamp (the stored
value is the compare-and-select shown in each instance's `ut`), addcmul (one fused multiply-add) and
lerp (the formula shown in its `ut`), and rsqrt, exp2 (approximate instructions), hardsigmoid and
hardswish. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32Specs
open Sol.UnSpecs (m0)

def addRef (x y : SymTerm) : SymTerm := .app2 (.fbin .add m0 .f32) x y
def subRef (x y : SymTerm) : SymTerm := .app2 (.fbin .sub m0 .f32) x y
def mulRef (x y : SymTerm) : SymTerm := .app2 (.fbin .mul m0 .f32) x y
def divRef (x y : SymTerm) : SymTerm := .app2 (.fbin .div m0 .f32) x y
def negRef (x : SymTerm) : SymTerm := .app1 (.fun1 .neg m0 .f32) x
def absRef (x : SymTerm) : SymTerm := .app1 (.fun1 .abs m0 .f32) x
def squareRef (x : SymTerm) : SymTerm := .app2 (.fbin .mul m0 .f32) x x
def floorRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) m0 (.flt .f32) (.flt .f32) .w32 .w32) x
def ceilRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) m0 (.flt .f32) (.flt .f32) .w32 .w32) x
def truncRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) m0 (.flt .f32) (.flt .f32) .w32 .w32) x
def roundRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rn) m0 (.flt .f32) (.flt .f32) .w32 .w32) x
def reciprocalRef (x : SymTerm) : SymTerm := .app1 (.fun1 .rcp m0 .f32) x
def sqrtRef (x : SymTerm) : SymTerm := .app1 (.fun1 .sqrt m0 .f32) x
def addcdivRef (x y z : SymTerm) : SymTerm := .app2 (.fbin .add m0 .f32) x (.app2 (.fbin .div m0 .f32) y z)

theorem add_ut : Sol.EwAddF32.ut = addRef := rfl
theorem sub_ut : Sol.EwSubF32.ut = subRef := rfl
theorem mul_ut : Sol.EwMulF32.ut = mulRef := rfl
theorem div_ut : Sol.EwDivF32.ut = divRef := rfl
theorem neg_ut : Sol.UnNegF32.ut = negRef := rfl
theorem abs_ut : Sol.UnAbsF32.ut = absRef := rfl
theorem square_ut : Sol.UnSquareF32.ut = squareRef := rfl
theorem floor_ut : Sol.UnFloorF32.ut = floorRef := rfl
theorem ceil_ut : Sol.UnCeilF32.ut = ceilRef := rfl
theorem trunc_ut : Sol.UnTruncF32.ut = truncRef := rfl
theorem round_ut : Sol.UnRoundF32.ut = roundRef := rfl
theorem reciprocal_ut : Sol.UnReciprocalF32.ut = reciprocalRef := rfl
theorem sqrt_ut : Sol.UnSqrtF32.ut = sqrtRef := rfl
theorem addcdiv_ut : Sol.TernAddcdivF32.ut = addcdivRef := rfl

end Sol.F32Specs
