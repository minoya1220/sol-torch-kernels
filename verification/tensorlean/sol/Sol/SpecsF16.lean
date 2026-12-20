import Sol.UnNegF16
import Sol.UnAbsF16
import Sol.UnSquareF16
import Sol.UnFloorF16
import Sol.UnCeilF16
import Sol.UnTruncF16
import Sol.UnRoundF16
import Sol.UnReciprocalF16
import Sol.UnSqrtF16
import Sol.EwAddF16
import Sol.EwSubF16
import Sol.EwMulF16
import Sol.EwDivF16

/-! # Reference computations for the fp16 instances

`UnSpecs.lean` and `EwSpecs.lean` with fp16 in place of bf16: each `*Ref` is the PyTorch op written by
hand in TensorLean's terms, and Lean checks (`rfl`) that each fp16 kernel stores exactly it. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.SpecsF16

def m0 : FMods := { rnd := none, ftz := false, sat := false, approx := false, full := false }

/-- `pack(r(lo c), r(hi c))`: the computation on each 16-bit half of a 32-bit cell. -/
def pairRef (r : SymTerm → SymTerm) (c : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r (.app1 (.lo .b32) c)) (r (.app1 (.hi .b32) c))

/-- torch's fp32 path: widen to fp32 (exact), apply `f`, round to nearest even fp16. -/
def viaF32 (f : SymTerm → SymTerm) (x : SymTerm) : SymTerm :=
  .app1 (.cvtData none m0 (.flt .f16) (.flt .f32) .w16 .w32)
    (f (.app1 (.cvtData none m0 (.flt .f32) (.flt .f16) .w32 .w16) x))

def negRef (x : SymTerm) : SymTerm := .app1 (.fun1 .neg m0 .f16) x
def floorRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) m0 (.flt .f16) (.flt .f16) .w16 .w16) x
def ceilRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) m0 (.flt .f16) (.flt .f16) .w16 .w16) x
def truncRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) m0 (.flt .f16) (.flt .f16) .w16 .w16) x
def squareRef (x : SymTerm) : SymTerm := .app2 (.fbin .mul m0 .f16) x x
def absRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.fun1 .abs m0 .f32) y
def roundRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.cvtData (some .rn) m0 (.flt .f32) (.flt .f32) .w32 .w32) y
def reciprocalRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.fun1 .rcp m0 .f32) y
def sqrtRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.fun1 .sqrt m0 .f32) y

theorem neg_ut : Sol.UnNegF16.ut = negRef := rfl
theorem neg_vt : Sol.UnNegF16.vt = pairRef negRef := rfl
theorem floor_ut : Sol.UnFloorF16.ut = floorRef := rfl
theorem floor_vt : Sol.UnFloorF16.vt = pairRef floorRef := rfl
theorem ceil_ut : Sol.UnCeilF16.ut = ceilRef := rfl
theorem ceil_vt : Sol.UnCeilF16.vt = pairRef ceilRef := rfl
theorem trunc_ut : Sol.UnTruncF16.ut = truncRef := rfl
theorem trunc_vt : Sol.UnTruncF16.vt = pairRef truncRef := rfl
theorem square_ut : Sol.UnSquareF16.ut = squareRef := rfl
theorem square_vt : Sol.UnSquareF16.vt = pairRef squareRef := rfl
theorem abs_ut : Sol.UnAbsF16.ut = absRef := rfl
theorem round_ut : Sol.UnRoundF16.ut = roundRef := rfl
theorem reciprocal_ut : Sol.UnReciprocalF16.ut = reciprocalRef := rfl
theorem sqrt_ut : Sol.UnSqrtF16.ut = sqrtRef := rfl

/-- `pack(r(lo c, lo d), r(hi c, hi d))`: the computation on each pair of 16-bit halves. -/
def pairRef2 (r : SymTerm → SymTerm → SymTerm) (c d : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (r (.app1 (.hi .b32) c) (.app1 (.hi .b32) d))

def widen (x : SymTerm) : SymTerm := .app1 (.cvtData none m0 (.flt .f32) (.flt .f16) .w32 .w16) x
def toBf16 (x : SymTerm) : SymTerm := .app1 (.cvtData none m0 (.flt .f16) (.flt .f32) .w16 .w32) x

def addRef (x y : SymTerm) : SymTerm := .app2 (.fbin .add m0 .f16) x y
def subRef (x y : SymTerm) : SymTerm := .app2 (.fbin .sub m0 .f16) x y
def mulRef (x y : SymTerm) : SymTerm := .app2 (.fbin .mul m0 .f16) x y
def divRef (x y : SymTerm) : SymTerm := toBf16 (.app2 (.fbin .div m0 .f32) (widen x) (widen y))

theorem add_ut : Sol.EwAddF16.ut = addRef := rfl
theorem add_vt : Sol.EwAddF16.vt = pairRef2 addRef := rfl
theorem sub_ut : Sol.EwSubF16.ut = subRef := rfl
theorem sub_vt : Sol.EwSubF16.vt = pairRef2 subRef := rfl
theorem mul_ut : Sol.EwMulF16.ut = mulRef := rfl
theorem mul_vt : Sol.EwMulF16.vt = pairRef2 mulRef := rfl
theorem div_ut : Sol.EwDivF16.ut = divRef := rfl

end Sol.SpecsF16
