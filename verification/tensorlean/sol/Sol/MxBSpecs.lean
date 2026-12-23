import Sol.MxAdd
import Sol.MxSub
import Sol.MxMul
import Sol.MxDiv
import Sol.MxAddF16
import Sol.MxSubF16
import Sol.MxMulF16
import Sol.MxDivF16
import Sol.EwSpecs
import Sol.SpecsF16
import Sol.F32Comm
import Sol.SsBSpecs

/-! # Reference computations for the bf16 and fp16 two-input kernels with a contiguous first input and a strided second input

The value stored for one output element (`bt`, tail windows) is exactly the reference from `EwSpecs`
(bf16) or `SpecsF16` (fp16), checked by `rfl`: one bf16 or fp16 operation for add, sub and mul, torch's
fp32 steps for div. In a full window each 32-bit store holds `mxPair r` of the first input's 32-bit cell
`c` and the second input's two elements `y`, `z`: `r (lo c) y` in the low half and `r (hi c) z` in the
high half. For sub this is checked by `rfl`. For add and mul the compiler puts the operands in the other
order; `add_vt_val` and `mul_vt_val` use `F32Comm` (exact add and mul commute in TensorLean's value
semantics) to show the stored value equals `mxPair r`'s, for every valuation and initial memory. For div
the two fp32 quotients are rounded together by one `cvt.rn.bf16x2.f32` (or `.f16x2`), checked by `rfl`
against `mxVia`; that this equals two separate roundings is that instruction's semantics in TensorLean,
not proved here (as for the contiguous kernels). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.MxBSpecs
open Sol.F32Comm

/-- `pack(r(lo c, y), r(hi c, z))`: the op on each half of the first input's 32-bit cell with the second
input's element for that half. -/
def mxPair (r : SymTerm → SymTerm → SymTerm) (c y z : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r (.app1 (.lo .b32) c) y) (r (.app1 (.hi .b32) c) z)

/-- The fp32 results of `r` on `(lo c, y)` and `(hi c, z)` rounded together into one 32-bit cell of
type `ty`, `(lo c, y)`'s in the low half. -/
def mxVia (ty : FTy) (r : SymTerm → SymTerm → SymTerm) (c y z : SymTerm) : SymTerm :=
  .app2 (.cvtPack ty) (Sol.SsBSpecs.inner2 r (.app1 (.hi .b32) c) z) (Sol.SsBSpecs.inner2 r (.app1 (.lo .b32) c) y)

theorem add_bt : Sol.MxAdd.bt = Sol.EwSpecs.addRef := rfl
theorem sub_bt : Sol.MxSub.bt = Sol.EwSpecs.subRef := rfl
theorem mul_bt : Sol.MxMul.bt = Sol.EwSpecs.mulRef := rfl
theorem div_bt : Sol.MxDiv.bt = Sol.EwSpecs.divRef := rfl
theorem add_bt_f16 : Sol.MxAddF16.bt = Sol.SpecsF16.addRef := rfl
theorem sub_bt_f16 : Sol.MxSubF16.bt = Sol.SpecsF16.subRef := rfl
theorem mul_bt_f16 : Sol.MxMulF16.bt = Sol.SpecsF16.mulRef := rfl
theorem div_bt_f16 : Sol.MxDivF16.bt = Sol.SpecsF16.divRef := rfl
theorem sub_vt : Sol.MxSub.vt = mxPair Sol.EwSpecs.subRef := rfl
theorem sub_vt_f16 : Sol.MxSubF16.vt = mxPair Sol.SpecsF16.subRef := rfl
theorem div_vt : Sol.MxDiv.vt = mxVia .bf16x2 Sol.EwSpecs.divRef := rfl
theorem div_vt_f16 : Sol.MxDivF16.vt = mxVia .f16x2 Sol.SpecsF16.divRef := rfl

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

macro "commpair" : tactic => `(tactic| (refine pack_congr _ _ ?_ ?_ <;>
  first | rfl | exact fbin_add_comm _ _ _ rfl _ rfl _ _ | exact fbin_mul_comm _ _ _ rfl _ rfl _ _))

theorem add_vt_val (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y z : SymTerm) :
    (Sol.MxAdd.vt c y z).evalVal env M0 = (mxPair Sol.EwSpecs.addRef c y z).evalVal env M0 := by commpair
theorem mul_vt_val (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y z : SymTerm) :
    (Sol.MxMul.vt c y z).evalVal env M0 = (mxPair Sol.EwSpecs.mulRef c y z).evalVal env M0 := by commpair
theorem add_vt_val_f16 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y z : SymTerm) :
    (Sol.MxAddF16.vt c y z).evalVal env M0 = (mxPair Sol.SpecsF16.addRef c y z).evalVal env M0 := by commpair
theorem mul_vt_val_f16 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y z : SymTerm) :
    (Sol.MxMulF16.vt c y z).evalVal env M0 = (mxPair Sol.SpecsF16.mulRef c y z).evalVal env M0 := by commpair

end Sol.MxBSpecs
#print axioms Sol.MxBSpecs.add_vt_val
#print axioms Sol.MxBSpecs.mul_vt_val_f16
