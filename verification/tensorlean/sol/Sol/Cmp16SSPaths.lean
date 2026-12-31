import Sol.Cmp16SSBody
import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit comparison kernel's paths, both inputs strided, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.Cmp16SS

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so ssa ssb : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so), (52, .w32, ssa), (56, .w32, ssb)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := Sol.Cmp16SSBody.eq
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 8
  w := .w8

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel (cmp : Fn2 := .fsetp .eq false .bf16 false) from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (cmp : Fn2) : Prop where
  check : (kernel cmp).check bd = true

end Sol.Cmp16SS
