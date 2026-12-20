import Sol.BaAdd
import Sol.BaSub
import Sol.BaMul
import Sol.BaDiv
import Sol.BaAddF16
import Sol.BaSubF16
import Sol.BaMulF16
import Sol.BaDivF16
import Sol.B16BSpecs

/-! # Reference computations for the bf16 and fp16 kernels with the first input broadcast

The value functions take the vector input's data first and the row's broadcast element second, while
the broadcast tensor is torch's first operand. So each tail value is `ut x y = r y x` for the op's
reference `r` (`EwSpecs`, `SpecsF16`), checked by `rfl`, and each vector cell is `bcPairA r`: `r` of
the broadcast element and each half of the vector input's cell. For sub this is checked by `rfl`; for
add and mul, where the compiler orders the operands differently in some halves, `F32Comm` shows every
cell has `bcPairA r`'s value. div's vector path is not checked here, as for the contiguous kernels. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.B16ASpecs
open Sol.F32Comm Sol.B16BSpecs

/-- `swap f x y = f y x`. -/
def swap (f : SymTerm → SymTerm → SymTerm) (x y : SymTerm) : SymTerm := f y x

/-- `pack(r(y, lo c), r(y, hi c))`: the op on the broadcast element and each half of a 32-bit cell. -/
def bcPairA (r : SymTerm → SymTerm → SymTerm) (c y : SymTerm) : SymTerm :=
  .app2 (.pack .b32) (r y (.app1 (.lo .b32) c)) (r y (.app1 (.hi .b32) c))

theorem add_ut : Sol.BaAdd.ut = swap Sol.EwSpecs.addRef := rfl
theorem sub_ut : Sol.BaSub.ut = swap Sol.EwSpecs.subRef := rfl
theorem mul_ut : Sol.BaMul.ut = swap Sol.EwSpecs.mulRef := rfl
theorem div_ut : Sol.BaDiv.ut = swap Sol.EwSpecs.divRef := rfl
theorem sub_vf : ∀ j, Sol.BaSub.vf j = bcPairA Sol.EwSpecs.subRef := by
  intro j; rcases j with _ | _ | _ | j <;> rfl
theorem add_ut_f16 : Sol.BaAddF16.ut = swap Sol.SpecsF16.addRef := rfl
theorem sub_ut_f16 : Sol.BaSubF16.ut = swap Sol.SpecsF16.subRef := rfl
theorem mul_ut_f16 : Sol.BaMulF16.ut = swap Sol.SpecsF16.mulRef := rfl
theorem div_ut_f16 : Sol.BaDivF16.ut = swap Sol.SpecsF16.divRef := rfl
theorem sub_vf_f16 : ∀ j, Sol.BaSubF16.vf j = bcPairA Sol.SpecsF16.subRef := by
  intro j; rcases j with _ | _ | _ | j <;> rfl

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem add_vf_val (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BaAdd.vf j c y).evalVal env M0 = (bcPairA Sol.EwSpecs.addRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair
theorem mul_vf_val (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BaMul.vf j c y).evalVal env M0 = (bcPairA Sol.EwSpecs.mulRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair
theorem add_vf_val_f16 (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BaAddF16.vf j c y).evalVal env M0 = (bcPairA Sol.SpecsF16.addRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair
theorem mul_vf_val_f16 (j : Nat) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (c y : SymTerm) :
    (Sol.BaMulF16.vf j c y).evalVal env M0 = (bcPairA Sol.SpecsF16.mulRef c y).evalVal env M0 := by
  rcases j with _ | _ | _ | j <;> commpair

end Sol.B16ASpecs
#print axioms Sol.B16ASpecs.add_vf_val
