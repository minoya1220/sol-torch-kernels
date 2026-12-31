import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 three-input kernel's paths, mixed strides (input 1 strided, input 2 strided, input 3 contiguous) -/

namespace Sol.F32XSSC

/-- The launch parameters, by offset. -/
def params (a b e o n W T p44 sa sb se so ssa ssb : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, e), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, se), (60, .w32, so), (64, .w32, ssa),
   (68, .w32, ssb)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "clamp_f32_ssc.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32Int32_Int32Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 4

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (bt : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app3 (.selp) (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 (.selp) (.app2 (.fsetp .ge false .f32 false) (.app3 (.selp) (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 (.selp) (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .f32 false) x y) y x))))
    (vt : SymTerm → SymTerm → SymTerm → SymTerm := fun x y z => .app3 (.selp) (.app2 (.fsetp .nan true .f32 false) z z) z (.app3 (.selp) (.app2 (.fsetp .ge false .f32 false) (.app3 (.selp) (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .f32 false) x y) y x)) z) z (.app3 (.selp) (.app2 (.fsetp .nan true .f32 false) y y) y (.app3 (.selp) (.app2 (.fsetp .le false .f32 false) x y) y x))))
    full vt tail bt from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (bt vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel bt vt).check bd = true

end Sol.F32XSSC
