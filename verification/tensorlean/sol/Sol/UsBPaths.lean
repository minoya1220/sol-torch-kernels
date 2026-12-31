import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit strided one-input kernel's paths

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.UsB

/-- The launch parameters, by offset. -/
def params (a o n W T p28 sa so ss : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, p28),
   (32, .w32, sa), (36, .w32, so), (40, .w32, ss)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "abs_bf16_s.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
  ps := (params 0 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm := fun x => .app1 (.cvtData none {} (CTy.flt .bf16) (CTy.flt .f32) .w16 .w32) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)))
    (pt : SymTerm → SymTerm → SymTerm := fun x y => .app2 (.cvtPack .bf16x2) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) y)) (.app1 (.fun1 .abs {} .f32) (.app1 (.cvtData none {} (CTy.flt .f32) (CTy.flt .bf16) .w32 .w16) x)))
    full pt tail ut from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm) (pt : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut pt).check bd = true

end Sol.UsB
