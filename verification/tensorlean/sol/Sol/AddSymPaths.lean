import Sol.AddBody
import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The add kernel's paths, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.AddSym

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := Sol.AddBf16.body
  ps := (params 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel
    (ut : SymTerm → SymTerm → SymTerm := fun x y => .app2 (.fbin .add {} .bf16) x y)
    (vt : SymTerm → SymTerm → SymTerm := fun c d => .app2 (.pack .b32) (.app2 (.fbin .add {} .bf16) (.app1 (.lo .b32) c) (.app1 (.lo .b32) d)) (.app2 (.fbin .add {} .bf16) (.app1 (.hi .b32) c) (.app1 (.hi .b32) d)))
    full vt tail ut from sample

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut vt : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut vt).check bd = true

end Sol.AddSym
