import Sol.UnNeg
import Sol.UnAbs
import Sol.UnSquare
import Sol.UnFloor
import Sol.UnCeil
import Sol.UnTrunc
import Sol.UnRound
import Sol.UnReciprocal
import Sol.UnSqrt

/-! # Reference computations for the one-input ops whose value is checked

Each `*Ref` is the PyTorch op written by hand as the computation torch specifies, in TensorLean's
terms, separately from what the generator reads off the kernel: a bf16 instruction that is the op itself (negation; rounding to an
integer toward −∞, +∞ or zero), a correctly rounded bf16 product, or torch's fp32 steps (widen to
fp32, the correctly rounded fp32 op, round to nearest even bf16). Lean checks (`rfl`) that the value
each kernel stores for one element (`ut`) is exactly that computation, and for the bf16-direct ops
that the value stored for a 32-bit pair (`vt`) is the computation on each half, packed.

Not checked here: for abs, round, reciprocal and sqrt the pair path converts both halves with one
`cvt.rn.bf16x2.f32`; that it equals two separate conversions is that instruction's semantics in
TensorLean, not proved. rsqrt, exp2, hardsigmoid and hardswish have no reference check at all. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UnSpecs

def m0 : FMods := { rnd := none, ftz := false, sat := false, approx := false, full := false }

/-- `pack(r(lo c), r(hi c))`: the computation on each bf16 half of a 32-bit cell. -/
def pairRef (r : SymTerm → SymTerm) (c : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r (.app1 (.lo .b32) c)) (r (.app1 (.hi .b32) c))

/-- torch's fp32 path: widen bf16 to fp32 (exact), apply `f`, round to nearest even bf16. -/
def viaF32 (f : SymTerm → SymTerm) (x : SymTerm) : SymTerm :=
  .app1 (.cvtData none m0 (.flt .bf16) (.flt .f32) .w16 .w32)
    (f (.app1 (.cvtData none m0 (.flt .f32) (.flt .bf16) .w32 .w16) x))

def negRef (x : SymTerm) : SymTerm := .app1 (.fun1 .neg m0 .bf16) x
def floorRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rm) m0 (.flt .bf16) (.flt .bf16) .w16 .w16) x
def ceilRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rp) m0 (.flt .bf16) (.flt .bf16) .w16 .w16) x
def truncRef (x : SymTerm) : SymTerm := .app1 (.cvtData (some .rz) m0 (.flt .bf16) (.flt .bf16) .w16 .w16) x
def squareRef (x : SymTerm) : SymTerm := .app2 (.fbin .mul m0 .bf16) x x
def absRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.fun1 .abs m0 .f32) y
def roundRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.cvtData (some .rn) m0 (.flt .f32) (.flt .f32) .w32 .w32) y
def reciprocalRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.fun1 .rcp m0 .f32) y
def sqrtRef : SymTerm → SymTerm := viaF32 fun y => .app1 (.fun1 .sqrt m0 .f32) y

theorem neg_ut : Sol.UnNeg.ut = negRef := rfl
theorem neg_vt : Sol.UnNeg.vt = pairRef negRef := rfl
theorem floor_ut : Sol.UnFloor.ut = floorRef := rfl
theorem floor_vt : Sol.UnFloor.vt = pairRef floorRef := rfl
theorem ceil_ut : Sol.UnCeil.ut = ceilRef := rfl
theorem ceil_vt : Sol.UnCeil.vt = pairRef ceilRef := rfl
theorem trunc_ut : Sol.UnTrunc.ut = truncRef := rfl
theorem trunc_vt : Sol.UnTrunc.vt = pairRef truncRef := rfl
theorem square_ut : Sol.UnSquare.ut = squareRef := rfl
theorem square_vt : Sol.UnSquare.vt = pairRef squareRef := rfl
theorem abs_ut : Sol.UnAbs.ut = absRef := rfl
theorem round_ut : Sol.UnRound.ut = roundRef := rfl
theorem reciprocal_ut : Sol.UnReciprocal.ut = reciprocalRef := rfl
theorem sqrt_ut : Sol.UnSqrt.ut = sqrtRef := rfl

end Sol.UnSpecs
