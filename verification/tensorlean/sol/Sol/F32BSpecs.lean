import Sol.BcAddF32
import Sol.BcSubF32
import Sol.BcMulF32
import Sol.BcDivF32
import Sol.F32Specs
import Sol.F32Comm

/-! # Reference computations for the fp32 broadcast kernels

For add, sub, mul and div with the second input broadcast along the row, Lean checks (`rfl`) that the
tail value `ut` is the torch fp32 op (`F32Specs`) on (first input, broadcast element), and that each
vector lane's value `vf j` is the same op, with the operands in the other order for add and mul in
lanes 1 to 3 (the compiler's choice: `b + a` in place of `a + b`). `add_vf_val` and `mul_vf_val`
then use `F32Comm` (exact add and mul commute in TensorLean's value semantics) to show that every
lane's value equals the reference's value, for every valuation and initial memory. maximum and
minimum are not checked against a separate reference. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32BSpecs
open Sol.F32Specs

def swap (f : SymTerm → SymTerm → SymTerm) (x y : SymTerm) : SymTerm := f y x

theorem add_ut : Sol.BcAddF32.ut = addRef := rfl
theorem add_vf0 : Sol.BcAddF32.vf 0 = addRef := rfl
theorem add_vf1 : Sol.BcAddF32.vf 1 = swap addRef := rfl
theorem add_vf2 : Sol.BcAddF32.vf 2 = swap addRef := rfl
theorem add_vf3 : Sol.BcAddF32.vf 3 = swap addRef := rfl
theorem mul_ut : Sol.BcMulF32.ut = mulRef := rfl
theorem mul_vf0 : Sol.BcMulF32.vf 0 = mulRef := rfl
theorem mul_vf1 : Sol.BcMulF32.vf 1 = swap mulRef := rfl
theorem mul_vf2 : Sol.BcMulF32.vf 2 = swap mulRef := rfl
theorem mul_vf3 : Sol.BcMulF32.vf 3 = swap mulRef := rfl
theorem sub_ut : Sol.BcSubF32.ut = subRef := rfl
theorem sub_vf : ∀ j, Sol.BcSubF32.vf j = subRef := by intro j; rcases j with _ | _ | _ | j <;> rfl
theorem div_ut : Sol.BcDivF32.ut = divRef := rfl
theorem div_vf : ∀ j, Sol.BcDivF32.vf j = divRef := by intro j; rcases j with _ | _ | _ | j <;> rfl

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Every lane of broadcast add has the value of the torch reference `a + b`. -/
theorem add_vf_val (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (A B : SymTerm) :
    (Sol.BcAddF32.vf j A B).evalVal env M0 = (addRef A B).evalVal env M0 := by
  rcases j with _ | _ | _ | j
  · rfl
  all_goals exact Sol.F32Comm.addRef_comm env M0 B A

/-- Every lane of broadcast mul has the value of the torch reference `a * b`. -/
theorem mul_vf_val (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (A B : SymTerm) :
    (Sol.BcMulF32.vf j A B).evalVal env M0 = (mulRef A B).evalVal env M0 := by
  rcases j with _ | _ | _ | j
  · rfl
  all_goals exact Sol.F32Comm.mulRef_comm env M0 B A

end Sol.F32BSpecs
#print axioms Sol.F32BSpecs.add_vf_val
#print axioms Sol.F32BSpecs.mul_vf_val
