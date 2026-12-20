import Sol.BaAddF32
import Sol.BaSubF32
import Sol.BaMulF32
import Sol.BaDivF32
import Sol.F32BSpecs

/-! # Reference computations for the fp32 kernels with the first input broadcast

The value functions take the vector input's element first and the row's broadcast element second,
while the broadcast tensor is torch's first operand. So for add, sub, mul and div Lean checks (`rfl`)
that the tail value `ut` and every vector lane's value `vf j` is the torch fp32 op (`F32Specs`) with
the arguments in that order: `ut x y = ref y x`, the broadcast element first. maximum and minimum are
not checked against a separate reference. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.F32ASpecs
open Sol.F32Specs Sol.F32BSpecs

theorem add_ut : Sol.BaAddF32.ut = swap addRef := rfl
theorem add_vf : ∀ j, Sol.BaAddF32.vf j = swap addRef := by intro j; rcases j with _ | _ | _ | j <;> rfl
theorem sub_ut : Sol.BaSubF32.ut = swap subRef := rfl
theorem sub_vf : ∀ j, Sol.BaSubF32.vf j = swap subRef := by intro j; rcases j with _ | _ | _ | j <;> rfl
theorem mul_ut : Sol.BaMulF32.ut = swap mulRef := rfl
theorem mul_vf : ∀ j, Sol.BaMulF32.vf j = swap mulRef := by intro j; rcases j with _ | _ | _ | j <;> rfl
theorem div_ut : Sol.BaDivF32.ut = swap divRef := rfl
theorem div_vf : ∀ j, Sol.BaDivF32.vf j = swap divRef := by intro j; rcases j with _ | _ | _ | j <;> rfl

end Sol.F32ASpecs
