import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The one-input kernel's paths

As for the add kernel (`AddSymPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. -/

namespace Sol.UnSym

/-- The launch parameters, by offset. -/
def params (a o n W T p28 sa so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, p28),
   (32, .w32, sa), (36, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "neg_bf16.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
  ps := (params 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm := fun x => .app1 (.fun1 .neg {} .bf16) x)
    (vt : SymTerm → SymTerm := fun c => .app2 (.pack .b32) (.app1 (.fun1 .neg {} .bf16) (.app1 (.lo .b32) c)) (.app1 (.fun1 .neg {} .bf16) (.app1 (.hi .b32) c)))
    full vt tail ut from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut vt : SymTerm → SymTerm) : Prop where
  check : (kernel ut vt).check bd = true

end Sol.UnSym
