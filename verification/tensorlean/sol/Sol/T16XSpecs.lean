import Sol.XClampBF16CCS
import Sol.XClampBF16CSC
import Sol.XClampBF16SCC
import Sol.XClampBF16CSS
import Sol.XClampBF16SCS
import Sol.XClampBF16SSC
import Sol.XAddcmulBF16CCS
import Sol.XAddcmulBF16CSC
import Sol.XAddcmulBF16SCC
import Sol.XAddcmulBF16CSS
import Sol.XAddcmulBF16SCS
import Sol.XAddcmulBF16SSC
import Sol.XClampF16CCS
import Sol.XClampF16CSC
import Sol.XClampF16SCC
import Sol.XClampF16CSS
import Sol.XClampF16SCS
import Sol.XClampF16SSC
import Sol.XAddcmulF16CCS
import Sol.XAddcmulF16CSC
import Sol.XAddcmulF16SCC
import Sol.XAddcmulF16CSS
import Sol.XAddcmulF16SCS
import Sol.XAddcmulF16SSC
import Sol.S3ClampBF16
import Sol.S3AddcmulBF16
import Sol.S3ClampF16
import Sol.S3AddcmulF16
import Sol.F32XSpecs

/-! # Value checks for the 16-bit three-input kernels with mixed strides

clamp and addcmul in bf16 and fp16 have no separate reference (their contiguous kernels are indexing and
memory only). Lean checks that each mixed-stride kernel stores the term of the kernel with all three
inputs strided (`S3*`, item 33): in the tail the same `ut`, and in full windows the same `ht` with each
contiguous input's operands taken as the low and high halves of its 32-bit cell (`rfl`). In four addcmul
kernels the full windows' mixed-precision fma (`fma.rn.f32.bf16`, `fma.rn.f32.f16`) has its two factors
in the other order, which has the same value for every valuation and memory (`ffmaMix_comm`). -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.T16XSpecs

set_option linter.unusedSectionVars false

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The mixed-precision fma's value (as `InfReplay.evalVal_ffmaMix_exact`, which is private there). -/
theorem evalVal_ffmaMix (m : FMods) (hsat : m.sat = false) (s : FTy) (hs : s = .bf16 ∨ s = .f16)
    (u v w : Val 𝕜) :
    Fn3.evalVal (.ffmaMix m .f32 s) u v w =
      ((FP.elem s false u).bind fun x => (FP.elem s false v).bind fun y =>
        (FP.elem FTy.f32 false w).bind fun z => (FP.fma x y z).map (Val.num FTy.f32.fmt)) := by
  have hrun : Fn3.evalVal (.ffmaMix m .f32 s) u v w =
      Scratch.run (.ffmaMix m .f32 s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits FTy.f32.width) 0 [u, v, w] := by
    cases u <;> cases v <;> cases w <;> rfl
  rw [hrun]
  rcases hs with rfl | rfl <;> (
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FTy.width, withSome, hsat]
    cases FP.elem (𝕜 := 𝕜) _ false u <;> simp
    cases FP.elem (𝕜 := 𝕜) _ false v <;> simp
    cases FP.elem (𝕜 := 𝕜) _ false w <;> simp
    cases FP.fma (𝕜 := 𝕜) _ _ _ <;> simp [PtxSem.Semantics.upd])

/-- For bf16 or fp16 factors and no saturation, `fma(x, y, z)` (fp32 accumulate) has the value of
`fma(y, x, z)`. -/
theorem ffmaMix_comm (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (m : FMods) (hm : m.sat = false) (s : FTy)
    (hs : s = .bf16 ∨ s = .f16) (x y z : SymTerm) :
    (SymTerm.app3 (.ffmaMix m .f32 s) x y z).evalVal env M0 =
      (SymTerm.app3 (.ffmaMix m .f32 s) y x z).evalVal env M0 := by
  simp only [SymTerm.evalVal]
  rcases (x.evalVal env M0) with _ | u <;> rcases (y.evalVal env M0) with _ | v <;>
    rcases (z.evalVal env M0) with _ | w <;> try simp only [Option.bind_none, Option.bind_some, bind]
  rw [evalVal_ffmaMix m hm s hs, evalVal_ffmaMix m hm s hs]
  rcases FP.elem s false u with _ | a <;> rcases FP.elem s false v with _ | b <;>
    simp [FP.fma, Sol.F32Comm.fp_mul_comm]
end

theorem clamp_bf16_ccs_tail : Sol.XClampBF16CCS.ut = Sol.S3ClampBF16.ut := rfl
theorem clamp_bf16_ccs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampBF16CCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) (.app1 (Fn1.lo PackTy.b32) y0) z0 (.app1 (Fn1.hi PackTy.b32) x1) (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem clamp_bf16_csc_tail : Sol.XClampBF16CSC.ut = Sol.S3ClampBF16.ut := rfl
theorem clamp_bf16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampBF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem clamp_bf16_scc_tail : Sol.XClampBF16SCC.ut = Sol.S3ClampBF16.ut := rfl
theorem clamp_bf16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampBF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem clamp_bf16_css_tail : Sol.XClampBF16CSS.ut = Sol.S3ClampBF16.ut := rfl
theorem clamp_bf16_css_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampBF16CSS.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 z0 (.app1 (Fn1.hi PackTy.b32) x1) y1 z1 := rfl
theorem clamp_bf16_scs_tail : Sol.XClampBF16SCS.ut = Sol.S3ClampBF16.ut := rfl
theorem clamp_bf16_scs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampBF16SCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) z0 x1 (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem clamp_bf16_ssc_tail : Sol.XClampBF16SSC.ut = Sol.S3ClampBF16.ut := rfl
theorem clamp_bf16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampBF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampBF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcmul_bf16_ccs_tail : Sol.XAddcmulBF16CCS.ut = Sol.S3AddcmulBF16.ut := rfl
theorem addcmul_bf16_ccs_full {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x0 y0 z0 x1 y1 z1 : SymTerm) :
    (Sol.XAddcmulBF16CCS.ht x0 y0 z0 x1 y1 z1).evalVal env M0 = (Sol.S3AddcmulBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) (.app1 (Fn1.lo PackTy.b32) y0) z0 (.app1 (Fn1.hi PackTy.b32) x1) (.app1 (Fn1.hi PackTy.b32) y1) z1).evalVal env M0 :=
  Sol.F32XSpecs.app2_congr env M0 (ffmaMix_comm env M0 _ rfl .bf16 (Or.inl rfl) _ _ _) (ffmaMix_comm env M0 _ rfl .bf16 (Or.inl rfl) _ _ _)
theorem addcmul_bf16_csc_tail : Sol.XAddcmulBF16CSC.ut = Sol.S3AddcmulBF16.ut := rfl
theorem addcmul_bf16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulBF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcmul_bf16_scc_tail : Sol.XAddcmulBF16SCC.ut = Sol.S3AddcmulBF16.ut := rfl
theorem addcmul_bf16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulBF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcmul_bf16_css_tail : Sol.XAddcmulBF16CSS.ut = Sol.S3AddcmulBF16.ut := rfl
theorem addcmul_bf16_css_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulBF16CSS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulBF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 z0 (.app1 (Fn1.hi PackTy.b32) x1) y1 z1 := rfl
theorem addcmul_bf16_scs_tail : Sol.XAddcmulBF16SCS.ut = Sol.S3AddcmulBF16.ut := rfl
theorem addcmul_bf16_scs_full {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x0 y0 z0 x1 y1 z1 : SymTerm) :
    (Sol.XAddcmulBF16SCS.ht x0 y0 z0 x1 y1 z1).evalVal env M0 = (Sol.S3AddcmulBF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) z0 x1 (.app1 (Fn1.hi PackTy.b32) y1) z1).evalVal env M0 :=
  Sol.F32XSpecs.app2_congr env M0 (ffmaMix_comm env M0 _ rfl .bf16 (Or.inl rfl) _ _ _) (ffmaMix_comm env M0 _ rfl .bf16 (Or.inl rfl) _ _ _)
theorem addcmul_bf16_ssc_tail : Sol.XAddcmulBF16SSC.ut = Sol.S3AddcmulBF16.ut := rfl
theorem addcmul_bf16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulBF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulBF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem clamp_f16_ccs_tail : Sol.XClampF16CCS.ut = Sol.S3ClampF16.ut := rfl
theorem clamp_f16_ccs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampF16CCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampF16.ht (.app1 (Fn1.lo PackTy.b32) x0) (.app1 (Fn1.lo PackTy.b32) y0) z0 (.app1 (Fn1.hi PackTy.b32) x1) (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem clamp_f16_csc_tail : Sol.XClampF16CSC.ut = Sol.S3ClampF16.ut := rfl
theorem clamp_f16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem clamp_f16_scc_tail : Sol.XClampF16SCC.ut = Sol.S3ClampF16.ut := rfl
theorem clamp_f16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem clamp_f16_css_tail : Sol.XClampF16CSS.ut = Sol.S3ClampF16.ut := rfl
theorem clamp_f16_css_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampF16CSS.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 z0 (.app1 (Fn1.hi PackTy.b32) x1) y1 z1 := rfl
theorem clamp_f16_scs_tail : Sol.XClampF16SCS.ut = Sol.S3ClampF16.ut := rfl
theorem clamp_f16_scs_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampF16SCS.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) z0 x1 (.app1 (Fn1.hi PackTy.b32) y1) z1 := rfl
theorem clamp_f16_ssc_tail : Sol.XClampF16SSC.ut = Sol.S3ClampF16.ut := rfl
theorem clamp_f16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XClampF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3ClampF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcmul_f16_ccs_tail : Sol.XAddcmulF16CCS.ut = Sol.S3AddcmulF16.ut := rfl
theorem addcmul_f16_ccs_full {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x0 y0 z0 x1 y1 z1 : SymTerm) :
    (Sol.XAddcmulF16CCS.ht x0 y0 z0 x1 y1 z1).evalVal env M0 = (Sol.S3AddcmulF16.ht (.app1 (Fn1.lo PackTy.b32) x0) (.app1 (Fn1.lo PackTy.b32) y0) z0 (.app1 (Fn1.hi PackTy.b32) x1) (.app1 (Fn1.hi PackTy.b32) y1) z1).evalVal env M0 :=
  Sol.F32XSpecs.app2_congr env M0 (ffmaMix_comm env M0 _ rfl .f16 (Or.inr rfl) _ _ _) (ffmaMix_comm env M0 _ rfl .f16 (Or.inr rfl) _ _ _)
theorem addcmul_f16_csc_tail : Sol.XAddcmulF16CSC.ut = Sol.S3AddcmulF16.ut := rfl
theorem addcmul_f16_csc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulF16CSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 (.app1 (Fn1.lo PackTy.b32) z0) (.app1 (Fn1.hi PackTy.b32) x1) y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcmul_f16_scc_tail : Sol.XAddcmulF16SCC.ut = Sol.S3AddcmulF16.ut := rfl
theorem addcmul_f16_scc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulF16SCC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) (.app1 (Fn1.lo PackTy.b32) z0) x1 (.app1 (Fn1.hi PackTy.b32) y1) (.app1 (Fn1.hi PackTy.b32) z1) := rfl
theorem addcmul_f16_css_tail : Sol.XAddcmulF16CSS.ut = Sol.S3AddcmulF16.ut := rfl
theorem addcmul_f16_css_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulF16CSS.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulF16.ht (.app1 (Fn1.lo PackTy.b32) x0) y0 z0 (.app1 (Fn1.hi PackTy.b32) x1) y1 z1 := rfl
theorem addcmul_f16_scs_tail : Sol.XAddcmulF16SCS.ut = Sol.S3AddcmulF16.ut := rfl
theorem addcmul_f16_scs_full {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x0 y0 z0 x1 y1 z1 : SymTerm) :
    (Sol.XAddcmulF16SCS.ht x0 y0 z0 x1 y1 z1).evalVal env M0 = (Sol.S3AddcmulF16.ht x0 (.app1 (Fn1.lo PackTy.b32) y0) z0 x1 (.app1 (Fn1.hi PackTy.b32) y1) z1).evalVal env M0 :=
  Sol.F32XSpecs.app2_congr env M0 (ffmaMix_comm env M0 _ rfl .f16 (Or.inr rfl) _ _ _) (ffmaMix_comm env M0 _ rfl .f16 (Or.inr rfl) _ _ _)
theorem addcmul_f16_ssc_tail : Sol.XAddcmulF16SSC.ut = Sol.S3AddcmulF16.ut := rfl
theorem addcmul_f16_ssc_full (x0 y0 z0 x1 y1 z1 : SymTerm) :
    Sol.XAddcmulF16SSC.ht x0 y0 z0 x1 y1 z1 = Sol.S3AddcmulF16.ht x0 y0 (.app1 (Fn1.lo PackTy.b32) z0) x1 y1 (.app1 (Fn1.hi PackTy.b32) z1) := rfl

end Sol.T16XSpecs
