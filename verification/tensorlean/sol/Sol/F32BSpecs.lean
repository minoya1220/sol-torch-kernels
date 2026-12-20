import Sol.BcAddF32
import Sol.BcSubF32
import Sol.BcMulF32
import Sol.BcDivF32
import Sol.F32Specs

/-! # Reference computations for the fp32 broadcast kernels

For add, sub, mul and div with the second input broadcast along the row, Lean checks (`rfl`) that the
tail value `ut` is the torch fp32 op (`F32Specs`) on (first input, broadcast element), and that each
vector lane's value `vf j` is the same op, with the operands in the other order for add and mul in
lanes 1 to 3 (the compiler's choice: `b + a` in place of `a + b`). That swap is exact in IEEE
arithmetic; it is not proved here. maximum and minimum are not checked against a separate
reference. -/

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

end Sol.F32BSpecs
