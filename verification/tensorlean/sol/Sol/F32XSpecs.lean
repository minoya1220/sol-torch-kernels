import Sol.XClampF32CCS
import Sol.XClampF32CSC
import Sol.XClampF32SCC
import Sol.XClampF32CSS
import Sol.XClampF32SCS
import Sol.XClampF32SSC
import Sol.XAddcmulF32CCS
import Sol.XAddcmulF32CSC
import Sol.XAddcmulF32SCC
import Sol.XAddcmulF32CSS
import Sol.XAddcmulF32SCS
import Sol.XAddcmulF32SSC
import Sol.XAddcdivF32CCS
import Sol.XAddcdivF32CSC
import Sol.XAddcdivF32SCC
import Sol.XAddcdivF32CSS
import Sol.XAddcdivF32SCS
import Sol.XAddcdivF32SSC
import Sol.XLerpF32CCS
import Sol.XLerpF32CSC
import Sol.XLerpF32SCC
import Sol.XLerpF32CSS
import Sol.XLerpF32SCS
import Sol.XLerpF32SSC
import Sol.TernClampF32
import Sol.TernAddcmulF32
import Sol.TernLerpF32
import Sol.F32Comm

/-! # Reference computations for the fp32 three-input kernels with mixed strides

addcdiv stores its `F32Specs` reference: the same term (`rfl`), or, in the full windows of one build,
the reference with the two operands of its add swapped, which has the same value by `F32Comm`. clamp,
addcmul and lerp have no separate reference; Lean checks that each mixed-stride kernel stores the
contiguous kernel's term, or a term that differs from it only by swapping the operands of a float
multiply, of a float add, or of an fma's product, which has the same value for every valuation and memory. -/

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.Bridge

namespace Sol.F32XSpecs

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

theorem app2_congr (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) {f : Fn2} {a b a' b' : SymTerm}
    (ha : a.evalVal env M0 = a'.evalVal env M0) (hb : b.evalVal env M0 = b'.evalVal env M0) :
    (SymTerm.app2 f a b).evalVal env M0 = (SymTerm.app2 f a' b').evalVal env M0 := by
  simp only [SymTerm.evalVal, ha, hb]

theorem selp_congr (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) {a b c a' b' c' : SymTerm}
    (ha : a.evalVal env M0 = a'.evalVal env M0) (hb : b.evalVal env M0 = b'.evalVal env M0)
    (hc : c.evalVal env M0 = c'.evalVal env M0) :
    (SymTerm.app3 .selp a b c).evalVal env M0 = (SymTerm.app3 .selp a' b' c').evalVal env M0 := by
  simp only [SymTerm.evalVal, ha, hb, hc]

/-- For any unpacked float type and no saturation, `fma(x, y, z)` has the value of `fma(y, x, z)`. -/
theorem ffma_comm (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (m : FMods) (hm : m.sat = false) (t : FTy)
    (ht : t.packed = false) (x y z : SymTerm) :
    (SymTerm.app3 (.ffma m t) x y z).evalVal env M0 = (SymTerm.app3 (.ffma m t) y x z).evalVal env M0 := by
  simp only [SymTerm.evalVal]
  rcases (x.evalVal env M0) with _ | u <;> rcases (y.evalVal env M0) with _ | v <;>
    rcases (z.evalVal env M0) with _ | w <;> try simp only [Option.bind_none, Option.bind_some, bind]
  rw [Fn3.evalVal_ffma m hm t ht, Fn3.evalVal_ffma m hm t ht]
  rcases FP.scalar t u with _ | a <;> rcases FP.scalar t v with _ | b <;> simp [FP.fma, F32Comm.fp_mul_comm]

theorem addcdiv_ccs_tail : Sol.XAddcdivF32CCS.bt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_ccs_tail : Sol.XClampF32CCS.bt = Sol.TernClampF32.ut := rfl
theorem addcmul_ccs_tail : Sol.XAddcmulF32CCS.bt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_ccs_tail : Sol.XLerpF32CCS.bt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_ccs_full : Sol.XAddcdivF32CCS.vt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_ccs_full : Sol.XClampF32CCS.vt = Sol.TernClampF32.ut := rfl
theorem addcmul_ccs_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XAddcmulF32CCS.vt x y z).evalVal env M0 = (Sol.TernAddcmulF32.ut x y z).evalVal env M0 :=
  ffma_comm env M0 _ rfl .f32 rfl _ _ _
theorem lerp_ccs_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XLerpF32CCS.vt x y z).evalVal env M0 = (Sol.TernLerpF32.ut x y z).evalVal env M0 :=
  selp_congr env M0 rfl rfl (app2_congr env M0 rfl (F32Comm.fbin_mul_comm env M0 _ rfl .f32 rfl _ _))
theorem addcdiv_csc_tail : Sol.XAddcdivF32CSC.bt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_csc_tail : Sol.XClampF32CSC.bt = Sol.TernClampF32.ut := rfl
theorem addcmul_csc_tail : Sol.XAddcmulF32CSC.bt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_csc_tail : Sol.XLerpF32CSC.bt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_csc_full : Sol.XAddcdivF32CSC.vt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_csc_full : Sol.XClampF32CSC.vt = Sol.TernClampF32.ut := rfl
theorem addcmul_csc_full : Sol.XAddcmulF32CSC.vt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_csc_full : Sol.XLerpF32CSC.vt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_scc_tail : Sol.XAddcdivF32SCC.bt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_scc_tail : Sol.XClampF32SCC.bt = Sol.TernClampF32.ut := rfl
theorem addcmul_scc_tail : Sol.XAddcmulF32SCC.bt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_scc_tail : Sol.XLerpF32SCC.bt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_scc_full : Sol.XAddcdivF32SCC.vt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_scc_full : Sol.XClampF32SCC.vt = Sol.TernClampF32.ut := rfl
theorem addcmul_scc_full : Sol.XAddcmulF32SCC.vt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_scc_full : Sol.XLerpF32SCC.vt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_css_tail : Sol.XAddcdivF32CSS.bt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_css_tail : Sol.XClampF32CSS.bt = Sol.TernClampF32.ut := rfl
theorem addcmul_css_tail : Sol.XAddcmulF32CSS.bt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_css_tail : Sol.XLerpF32CSS.bt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_css_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XAddcdivF32CSS.vt x y z).evalVal env M0 = (Sol.F32Specs.addcdivRef x y z).evalVal env M0 :=
  F32Comm.fbin_add_comm env M0 _ rfl .f32 rfl _ _
theorem clamp_css_full : Sol.XClampF32CSS.vt = Sol.TernClampF32.ut := rfl
theorem addcmul_css_full : Sol.XAddcmulF32CSS.vt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_css_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XLerpF32CSS.vt x y z).evalVal env M0 = (Sol.TernLerpF32.ut x y z).evalVal env M0 :=
  selp_congr env M0 rfl rfl (app2_congr env M0 rfl (F32Comm.fbin_mul_comm env M0 _ rfl .f32 rfl _ _))
theorem addcdiv_scs_tail : Sol.XAddcdivF32SCS.bt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_scs_tail : Sol.XClampF32SCS.bt = Sol.TernClampF32.ut := rfl
theorem addcmul_scs_tail : Sol.XAddcmulF32SCS.bt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_scs_tail : Sol.XLerpF32SCS.bt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_scs_full : Sol.XAddcdivF32SCS.vt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_scs_full : Sol.XClampF32SCS.vt = Sol.TernClampF32.ut := rfl
theorem addcmul_scs_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XAddcmulF32SCS.vt x y z).evalVal env M0 = (Sol.TernAddcmulF32.ut x y z).evalVal env M0 :=
  ffma_comm env M0 _ rfl .f32 rfl _ _ _
theorem lerp_scs_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XLerpF32SCS.vt x y z).evalVal env M0 = (Sol.TernLerpF32.ut x y z).evalVal env M0 :=
  selp_congr env M0 rfl rfl (app2_congr env M0 rfl (F32Comm.fbin_mul_comm env M0 _ rfl .f32 rfl _ _))
theorem addcdiv_ssc_tail : Sol.XAddcdivF32SSC.bt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_ssc_tail : Sol.XClampF32SSC.bt = Sol.TernClampF32.ut := rfl
theorem addcmul_ssc_tail : Sol.XAddcmulF32SSC.bt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_ssc_tail : Sol.XLerpF32SSC.bt = Sol.TernLerpF32.ut := rfl
theorem addcdiv_ssc_full : Sol.XAddcdivF32SSC.vt = Sol.F32Specs.addcdivRef := rfl
theorem clamp_ssc_full : Sol.XClampF32SSC.vt = Sol.TernClampF32.ut := rfl
theorem addcmul_ssc_full : Sol.XAddcmulF32SSC.vt = Sol.TernAddcmulF32.ut := rfl
theorem lerp_ssc_full (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y z : SymTerm) :
    (Sol.XLerpF32SSC.vt x y z).evalVal env M0 = (Sol.TernLerpF32.ut x y z).evalVal env M0 :=
  selp_congr env M0 rfl (ffma_comm env M0 _ rfl .f32 rfl _ _ _) rfl

end Sol.F32XSpecs
