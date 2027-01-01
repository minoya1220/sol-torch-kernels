import Sol.F32S3LKernels
import Sol.F32XSpecs

/-! # Reference computation for the fp32 lerp kernel with all inputs strided

lerp has no separate reference; Lean checks that the tail stores the contiguous kernel's term (`rfl`),
and that the full windows store a term that differs from it only by the order of an fma's product,
which has the same value for every valuation and memory (`F32XSpecs.ffma_comm`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.S3LSpecs

theorem lerp_tail : Sol.S3LLerpF32.bt = Sol.TernLerpF32.ut := rfl

theorem lerp_full {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.S3LLerpF32.vt x y z).evalVal env M0 = (Sol.TernLerpF32.ut x y z).evalVal env M0 :=
  Sol.F32XSpecs.selp_congr env M0 rfl (Sol.F32XSpecs.ffma_comm env M0 _ rfl .f32 rfl _ _ _) rfl

end Sol.S3LSpecs
