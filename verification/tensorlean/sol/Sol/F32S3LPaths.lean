import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 three-input kernel's paths, all inputs strided

As for the two-input kernel (`F32Paths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. -/

namespace Sol.F32S3L

/-- The launch parameters, by offset. -/
def params (a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, d), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, sd), (60, .w32, so), (64, .w32, ssa),
   (68, .w32, ssb), (72, .w32, ssd)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "lerp_f32_sss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 4

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (bt : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app3 (.selp) (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) z (.app2 (.fbin .sub {} .f32) y x) x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z))))
    (vt : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app3 (.selp) (.app2 (.fsetp .lt false .f32 false) (.app1 (.fun1 .abs {} .f32) z) (.const 1056964608)) (.app3 (.ffma {} .f32) (.app2 (.fbin .sub {} .f32) y x) z x) (.app2 (.fbin .sub {} .f32) y (.app2 (.fbin .mul {} .f32) (.app2 (.fbin .sub {} .f32) y x) (.app2 (.fbin .sub {} .f32) (.const 1065353216) z))))
    full vt tail bt from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (bt vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel bt vt).check bd = true

end Sol.F32S3L
