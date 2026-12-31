import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal Frontend
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The vector-width-1 16-bit one-input kernel's paths

Three paths: the thread has no row (`t ≥ T`), its element is in the row (`0 ≤ r < n`), or it is not.
Each is a run of `pathExec` with a decision table for the branch guards it meets. -/

namespace Sol.V1HU

/-- The launch parameters, by offset. -/
def params (a o n W T p28 sa so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, p28),
   (32, .w32, sa), (36, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := stmt_of% (include_str "neg_bf16_v1.ptx") "kernel_cutlass_kernel_cutlasscutecore_Pointerobjectat_ptrbf16gmem____Int32_Int32Int32_Int32_0"
  ps := (params 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  K := 1
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (u : SymTerm → SymTerm := fun x => .app1 (.fun1 .neg {} .bf16) x) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (u : SymTerm → SymTerm) : Prop where
  check : (kernel u).check bd = true

end Sol.V1HU
