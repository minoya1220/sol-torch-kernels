import Sol.F32Specs
import Reconstruct.Bridge

/-! # Commutativity of fp32 add and mul in TensorLean's value semantics

TensorLean evaluates a float add or mul exactly (`FP.add`, `FP.mul` on `ExtReal`, with IEEE's rules for
infinities and NaN). These lemmas show that the value of `a + b` equals the value of `b + a`, and the
same for `*`, for every valuation and initial memory and every unpacked float type (fp32, bf16, fp16). They let a kernel whose compiled code computes
`b + a` be checked against a reference written `a + b`. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.Bridge

namespace Sol.F32Comm
open Sol.F32Specs

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

theorem fp_add_comm (a b : ExtReal 𝕜) : FP.add a b = FP.add b a := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y <;> simp [FP.add, add_comm]

theorem fp_mul_comm (a b : ExtReal 𝕜) : FP.mul a b = FP.mul b a := by
  rcases a with _ | _ | x <;> rcases b with _ | _ | y <;> simp [FP.mul, mul_comm] <;> rfl

/-- For any unpacked float type and no saturation, the value of `x + y` is the value of `y + x`. -/
theorem fbin_add_comm [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (m : FMods)
    (hm : m.sat = false) (t : FTy) (ht : t.packed = false) (x y : SymTerm) :
    (SymTerm.app2 (.fbin .add m t) x y).evalVal env M0 = (SymTerm.app2 (.fbin .add m t) y x).evalVal env M0 := by
  simp only [SymTerm.evalVal]
  rcases (x.evalVal env M0) with _ | u <;> rcases (y.evalVal env M0) with _ | v <;>
    simp only [Option.bind_none, Option.bind_some, bind]
  rw [Fn2.evalVal_fbin_nosat env M0 .add m hm t ht, Fn2.evalVal_fbin_nosat env M0 .add m hm t ht]
  rcases FP.scalar t u with _ | a <;> rcases FP.scalar t v with _ | b <;> simp [FP.bin, fp_add_comm]

/-- For any unpacked float type and no saturation, the value of `x * y` is the value of `y * x`. -/
theorem fbin_mul_comm [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (m : FMods)
    (hm : m.sat = false) (t : FTy) (ht : t.packed = false) (x y : SymTerm) :
    (SymTerm.app2 (.fbin .mul m t) x y).evalVal env M0 = (SymTerm.app2 (.fbin .mul m t) y x).evalVal env M0 := by
  simp only [SymTerm.evalVal]
  rcases (x.evalVal env M0) with _ | u <;> rcases (y.evalVal env M0) with _ | v <;>
    simp only [Option.bind_none, Option.bind_some, bind]
  rw [Fn2.evalVal_fbin_nosat env M0 .mul m hm t ht, Fn2.evalVal_fbin_nosat env M0 .mul m hm t ht]
  rcases FP.scalar t u with _ | a <;> rcases FP.scalar t v with _ | b <;> simp [FP.bin, fp_mul_comm]

/-- A packed pair's value depends only on its halves' values. -/
theorem pack_congr [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) {a b a' b' : SymTerm}
    (ha : a.evalVal env M0 = a'.evalVal env M0) (hb : b.evalVal env M0 = b'.evalVal env M0) :
    (SymTerm.app2 (.pack .b32) a b).evalVal env M0 = (SymTerm.app2 (.pack .b32) a' b').evalVal env M0 := by
  simp only [SymTerm.evalVal, ha, hb]

/-- The value of `x + y` (fp32, no saturation) is the value of `y + x`. -/
theorem addRef_comm [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y : SymTerm) :
    (addRef x y).evalVal env M0 = (addRef y x).evalVal env M0 :=
  fbin_add_comm env M0 _ rfl .f32 rfl x y

/-- The value of `x * y` (fp32, no saturation) is the value of `y * x`. -/
theorem mulRef_comm [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y : SymTerm) :
    (mulRef x y).evalVal env M0 = (mulRef y x).evalVal env M0 :=
  fbin_mul_comm env M0 _ rfl .f32 rfl x y

end Sol.F32Comm
