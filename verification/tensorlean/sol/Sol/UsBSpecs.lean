import Sol.UsNeg
import Sol.UsNegF16
import Sol.UsAbs
import Sol.UsAbsF16
import Sol.UsSquare
import Sol.UsSquareF16
import Sol.UsFloor
import Sol.UsFloorF16
import Sol.UsCeil
import Sol.UsCeilF16
import Sol.UsTrunc
import Sol.UsTruncF16
import Sol.UsRound
import Sol.UsRoundF16
import Sol.UsReciprocal
import Sol.UsReciprocalF16
import Sol.UsSqrt
import Sol.UsSqrtF16
import Sol.UsRsqrt
import Sol.UsRsqrtF16
import Sol.UsExp2
import Sol.UsExp2F16
import Sol.UsHardsigmoid
import Sol.UsHardsigmoidF16
import Sol.UsHardswish
import Sol.UsHardswishF16
import Sol.UnRsqrt
import Sol.UnRsqrtF16
import Sol.UnExp2
import Sol.UnExp2F16
import Sol.UnHardsigmoid
import Sol.UnHardsigmoidF16
import Sol.UnHardswish
import Sol.UnHardswishF16
import Sol.UnSpecs
import Sol.SpecsF16

/-! # Reference computations for the strided one-input bf16 and fp16 kernels

The strided kernel reads each input element by itself. In a tail window it stores the single-element
computation `ut`. In a full window each 32-bit store holds two results, `pt` of the two input elements.

* `ut`: neg, floor, ceil, trunc and square store their reference op exactly (one bf16 or fp16
  instruction). abs, round, reciprocal and sqrt store torch's fp32 steps (widen, correctly rounded fp32
  op, round back). rsqrt, exp2, hardsigmoid and hardswish have no separate reference; Lean checks only
  that the strided kernel stores the same term as the contiguous width-8 kernel's single element.
* `pt`: for neg, floor, ceil, trunc and square it is the reference op on each element, packed. For the
  other eight ops it is the same fp32 computation as `ut` on each element, with the two fp32 results
  rounded together by one `cvt.rn.bf16x2.f32` (or `.f16x2`). That this equals two separate roundings
  is that instruction's semantics in TensorLean, not proved here (as for the contiguous kernels).

relu and leaky_relu do not fit the strided template (see VERIFICATION.md). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.UsBSpecs

/-- `ut x` with its outermost operation removed: for the fp32-path ops, the fp32 result before it is
rounded back to 16 bits. -/
def inner (u : SymTerm → SymTerm) (x : SymTerm) : SymTerm :=
  match u x with
  | .app1 _ t => t
  | t => t

/-- Two results packed into one 32-bit cell, `r x` in the low half. -/
def pairPack (r : SymTerm → SymTerm) (x y : SymTerm) : SymTerm := .app2 (.pack .b32) (r x) (r y)

/-- The fp32 results for `x` and `y` rounded together into one 32-bit cell of type `ty`, `x` in the low
half (`cvt.rn.<ty>.f32 d, hi, lo`). -/
def pairVia (ty : FTy) (u : SymTerm → SymTerm) (x y : SymTerm) : SymTerm :=
  .app2 (.cvtPack ty) (inner u y) (inner u x)

theorem neg_bf16 : Sol.UsNeg.ut = Sol.UnSpecs.negRef := rfl
theorem neg_f16 : Sol.UsNegF16.ut = Sol.SpecsF16.negRef := rfl
theorem abs_bf16 : Sol.UsAbs.ut = Sol.UnSpecs.absRef := rfl
theorem abs_f16 : Sol.UsAbsF16.ut = Sol.SpecsF16.absRef := rfl
theorem square_bf16 : Sol.UsSquare.ut = Sol.UnSpecs.squareRef := rfl
theorem square_f16 : Sol.UsSquareF16.ut = Sol.SpecsF16.squareRef := rfl
theorem floor_bf16 : Sol.UsFloor.ut = Sol.UnSpecs.floorRef := rfl
theorem floor_f16 : Sol.UsFloorF16.ut = Sol.SpecsF16.floorRef := rfl
theorem ceil_bf16 : Sol.UsCeil.ut = Sol.UnSpecs.ceilRef := rfl
theorem ceil_f16 : Sol.UsCeilF16.ut = Sol.SpecsF16.ceilRef := rfl
theorem trunc_bf16 : Sol.UsTrunc.ut = Sol.UnSpecs.truncRef := rfl
theorem trunc_f16 : Sol.UsTruncF16.ut = Sol.SpecsF16.truncRef := rfl
theorem round_bf16 : Sol.UsRound.ut = Sol.UnSpecs.roundRef := rfl
theorem round_f16 : Sol.UsRoundF16.ut = Sol.SpecsF16.roundRef := rfl
theorem reciprocal_bf16 : Sol.UsReciprocal.ut = Sol.UnSpecs.reciprocalRef := rfl
theorem reciprocal_f16 : Sol.UsReciprocalF16.ut = Sol.SpecsF16.reciprocalRef := rfl
theorem sqrt_bf16 : Sol.UsSqrt.ut = Sol.UnSpecs.sqrtRef := rfl
theorem sqrt_f16 : Sol.UsSqrtF16.ut = Sol.SpecsF16.sqrtRef := rfl
theorem rsqrt_bf16_same_as_contiguous : Sol.UsRsqrt.ut = Sol.UnRsqrt.ut := rfl
theorem rsqrt_f16_same_as_contiguous : Sol.UsRsqrtF16.ut = Sol.UnRsqrtF16.ut := rfl
theorem exp2_bf16_same_as_contiguous : Sol.UsExp2.ut = Sol.UnExp2.ut := rfl
theorem exp2_f16_same_as_contiguous : Sol.UsExp2F16.ut = Sol.UnExp2F16.ut := rfl
theorem hardsigmoid_bf16_same_as_contiguous : Sol.UsHardsigmoid.ut = Sol.UnHardsigmoid.ut := rfl
theorem hardsigmoid_f16_same_as_contiguous : Sol.UsHardsigmoidF16.ut = Sol.UnHardsigmoidF16.ut := rfl
theorem hardswish_bf16_same_as_contiguous : Sol.UsHardswish.ut = Sol.UnHardswish.ut := rfl
theorem hardswish_f16_same_as_contiguous : Sol.UsHardswishF16.ut = Sol.UnHardswishF16.ut := rfl

theorem neg_bf16_pt : Sol.UsNeg.pt = pairPack Sol.UnSpecs.negRef := rfl
theorem neg_f16_pt : Sol.UsNegF16.pt = pairPack Sol.SpecsF16.negRef := rfl
theorem floor_bf16_pt : Sol.UsFloor.pt = pairPack Sol.UnSpecs.floorRef := rfl
theorem floor_f16_pt : Sol.UsFloorF16.pt = pairPack Sol.SpecsF16.floorRef := rfl
theorem ceil_bf16_pt : Sol.UsCeil.pt = pairPack Sol.UnSpecs.ceilRef := rfl
theorem ceil_f16_pt : Sol.UsCeilF16.pt = pairPack Sol.SpecsF16.ceilRef := rfl
theorem trunc_bf16_pt : Sol.UsTrunc.pt = pairPack Sol.UnSpecs.truncRef := rfl
theorem trunc_f16_pt : Sol.UsTruncF16.pt = pairPack Sol.SpecsF16.truncRef := rfl
theorem square_bf16_pt : Sol.UsSquare.pt = pairPack Sol.UnSpecs.squareRef := rfl
theorem square_f16_pt : Sol.UsSquareF16.pt = pairPack Sol.SpecsF16.squareRef := rfl
theorem abs_bf16_pt : Sol.UsAbs.pt = pairVia .bf16x2 Sol.UsAbs.ut := rfl
theorem abs_f16_pt : Sol.UsAbsF16.pt = pairVia .f16x2 Sol.UsAbsF16.ut := rfl
theorem round_bf16_pt : Sol.UsRound.pt = pairVia .bf16x2 Sol.UsRound.ut := rfl
theorem round_f16_pt : Sol.UsRoundF16.pt = pairVia .f16x2 Sol.UsRoundF16.ut := rfl
theorem reciprocal_bf16_pt : Sol.UsReciprocal.pt = pairVia .bf16x2 Sol.UsReciprocal.ut := rfl
theorem reciprocal_f16_pt : Sol.UsReciprocalF16.pt = pairVia .f16x2 Sol.UsReciprocalF16.ut := rfl
theorem sqrt_bf16_pt : Sol.UsSqrt.pt = pairVia .bf16x2 Sol.UsSqrt.ut := rfl
theorem sqrt_f16_pt : Sol.UsSqrtF16.pt = pairVia .f16x2 Sol.UsSqrtF16.ut := rfl
theorem rsqrt_bf16_pt : Sol.UsRsqrt.pt = pairVia .bf16x2 Sol.UsRsqrt.ut := rfl
theorem rsqrt_f16_pt : Sol.UsRsqrtF16.pt = pairVia .f16x2 Sol.UsRsqrtF16.ut := rfl
theorem exp2_bf16_pt : Sol.UsExp2.pt = pairVia .bf16x2 Sol.UsExp2.ut := rfl
theorem exp2_f16_pt : Sol.UsExp2F16.pt = pairVia .f16x2 Sol.UsExp2F16.ut := rfl
theorem hardsigmoid_bf16_pt : Sol.UsHardsigmoid.pt = pairVia .bf16x2 Sol.UsHardsigmoid.ut := rfl
theorem hardsigmoid_f16_pt : Sol.UsHardsigmoidF16.pt = pairVia .f16x2 Sol.UsHardsigmoidF16.ut := rfl
theorem hardswish_bf16_pt : Sol.UsHardswish.pt = pairVia .bf16x2 Sol.UsHardswish.ut := rfl
theorem hardswish_f16_pt : Sol.UsHardswishF16.pt = pairVia .f16x2 Sol.UsHardswishF16.ut := rfl

end Sol.UsBSpecs
