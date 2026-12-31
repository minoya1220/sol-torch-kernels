import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 two-input kernel's paths, symbolic shapes -/

namespace Sol.F32

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T), (36, .w32, p36),
   (40, .w32, sa), (44, .w32, sb), (48, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "add_f32.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrf32gmem____Int32_Int32Int32Int32_Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 4

/-- What an fp32 two-input kernel with the stored value `ut` does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm → SymTerm := fun x y => .app2 (.fbin .add {} .f32) x y) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel ut` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32
