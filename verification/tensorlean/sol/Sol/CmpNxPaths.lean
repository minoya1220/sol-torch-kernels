import Sol.CmpNxBody
import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 comparison kernel's paths, the first input strided and the second contiguous, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.CmpNx

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so ssa : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so), (52, .w32, ssa)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := Sol.CmpNxBody.eq
  ps := (params 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 4
  w := .w8

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel (cmp : Fn2 := .fsetp .eq false .f32 false) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (cmp : Fn2) : Prop where
  check : (kernel cmp).check bd = true

end Sol.CmpNx
