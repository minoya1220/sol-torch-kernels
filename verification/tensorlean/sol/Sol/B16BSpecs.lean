import Sol.BcAdd
import Sol.BcSub
import Sol.BcMul
import Sol.BcDiv
import Sol.BcAddF16
import Sol.BcSubF16
import Sol.BcMulF16
import Sol.BcDivF16
import Sol.EwSpecs
import Sol.SpecsF16
import Sol.F32Comm

/-! # Reference computations for the bf16 and fp16 kernels with the second input broadcast

Each tail value `ut` is the op's reference from `EwSpecs` (bf16) or `SpecsF16` (fp16), checked by
`rfl`. In the vector path each 32-bit output cell holds `bcPair r` of the first input's cell and the
broadcast element: `r` on each half with that element. For sub this is checked by `rfl`. For add and
mul the compiler puts the operands in the other order in some halves; `add_vf_val` and `mul_vf_val`
use `F32Comm` (exact add and mul commute in TensorLean's value semantics) to show every cell has
`bcPair r`'s value, for every valuation and initial memory. For div the vector path converts both
halves with one paired rounding instruction and is not checked here, as for the contiguous kernels. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.B16BSpecs
open Sol.F32Comm

/-- `pack(r(lo c, y), r(hi c, y))`: the op on each half of a 32-bit cell with the broadcast element. -/
def bcPair (r : SymTerm → SymTerm → SymTerm) (c y : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r (.app1 (.lo .b32) c) y) (r (.app1 (.hi .b32) c) y)

theorem add_ut : Sol.BcAdd.ut = Sol.EwSpecs.addRef := rfl
theorem sub_ut : Sol.BcSub.ut = Sol.EwSpecs.subRef := rfl
theorem mul_ut : Sol.BcMul.ut = Sol.EwSpecs.mulRef := rfl
theorem div_ut : Sol.BcDiv.ut = Sol.EwSpecs.divRef := rfl
theorem sub_vf : ∀ j, Sol.BcSub.vf j = bcPair Sol.EwSpecs.subRef := by
  intro j; rcases j with _ | _ | _ | j <;> rfl
theorem add_ut_f16 : Sol.BcAddF16.ut = Sol.SpecsF16.addRef := rfl
theorem sub_ut_f16 : Sol.BcSubF16.ut = Sol.SpecsF16.subRef := rfl
theorem mul_ut_f16 : Sol.BcMulF16.ut = Sol.SpecsF16.mulRef := rfl
theorem div_ut_f16 : Sol.BcDivF16.ut = Sol.SpecsF16.divRef := rfl
theorem sub_vf_f16 : ∀ j, Sol.BcSubF16.vf j = bcPair Sol.SpecsF16.subRef := by
  intro j; rcases j with _ | _ | _ | j <;> rfl

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

macro "commpair" : tactic => `(tactic| (refine pack_congr _ _ ?_ ?_ <;>
  first | rfl | exact fbin_add_comm _ _ _ rfl _ rfl _ _ | exact fbin_mul_comm _ _ _ rfl _ rfl _ _))

theorem add_vf_val (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BcAdd.vf j c y).evalVal env M0 = (bcPair Sol.EwSpecs.addRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair
theorem mul_vf_val (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BcMul.vf j c y).evalVal env M0 = (bcPair Sol.EwSpecs.mulRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair
theorem add_vf_val_f16 (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BcAddF16.vf j c y).evalVal env M0 = (bcPair Sol.SpecsF16.addRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair
theorem mul_vf_val_f16 (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BcMulF16.vf j c y).evalVal env M0 = (bcPair Sol.SpecsF16.mulRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair

end Sol.B16BSpecs
#print axioms Sol.B16BSpecs.add_vf_val
#print axioms Sol.B16BSpecs.mul_vf_val_f16
