import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit two-input kernel's paths, both inputs strided

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.UsBB

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so ssa ssb : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so), (52, .w32, ssa), (56, .w32, ssb)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "add_bf16_ss.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectatutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32Int32_Int32Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (bt : SymTerm → SymTerm → SymTerm := fun x y => .app2 (.fbin .add {} .bf16) x y)
    (qt : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm := fun x y z w => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) x y) (.app2 (.fbin .add {} .bf16) z w))
    full qt tail bt from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (bt : SymTerm → SymTerm → SymTerm) (qt : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel bt qt).check bd = true

end Sol.UsBB
