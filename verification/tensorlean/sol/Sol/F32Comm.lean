import Sol.F32Specs
import Reconstruct.Bridge

/-! # Commutativity of fp32 add and mul in TensorLean's value semantics

TensorLean evaluates a float add or mul exactly (`FP.add`, `FP.mul` on `ExtReal`, with IEEE's rules for
infinities and NaN). These lemmas show that the value of `a + b` equals the value of `b + a`, and the
same for `*`, for every valuation and initial memory. They let a kernel whose compiled code computes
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

/-- The value of `x + y` (fp32, no saturation) is the value of `y + x`. -/
theorem addRef_comm [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y : SymTerm) :
    (addRef x y).evalVal env M0 = (addRef y x).evalVal env M0 := by
  simp only [addRef, SymTerm.evalVal]
  rcases (x.evalVal env M0) with _ | u <;> rcases (y.evalVal env M0) with _ | v <;>
    simp only [Option.bind_none, Option.bind_some, bind]
  rw [Fn2.evalVal_fbin_nosat env M0 .add UnSpecs.m0 rfl .f32 rfl, Fn2.evalVal_fbin_nosat env M0 .add UnSpecs.m0 rfl .f32 rfl]
  rcases FP.scalar FTy.f32 u with _ | a <;> rcases FP.scalar FTy.f32 v with _ | b <;> simp [FP.bin, fp_add_comm]

/-- The value of `x * y` (fp32, no saturation) is the value of `y * x`. -/
theorem mulRef_comm [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y : SymTerm) :
    (mulRef x y).evalVal env M0 = (mulRef y x).evalVal env M0 := by
  simp only [mulRef, SymTerm.evalVal]
  rcases (x.evalVal env M0) with _ | u <;> rcases (y.evalVal env M0) with _ | v <;>
    simp only [Option.bind_none, Option.bind_some, bind]
  rw [Fn2.evalVal_fbin_nosat env M0 .mul UnSpecs.m0 rfl .f32 rfl, Fn2.evalVal_fbin_nosat env M0 .mul UnSpecs.m0 rfl .f32 rfl]
  rcases FP.scalar FTy.f32 u with _ | a <;> rcases FP.scalar FTy.f32 v with _ | b <;> simp [FP.bin, fp_mul_comm]

end Sol.F32Comm
