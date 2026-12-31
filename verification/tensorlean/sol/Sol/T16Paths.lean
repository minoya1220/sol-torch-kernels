import Sol.T16Nodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The bf16 and fp16 three-input kernels' paths, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.T16
open Sol.T16.N

/-- The launch parameters, by offset. -/
def params (a b e o n W T p44 sa sb se so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, e), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, se), (60, .w32, so)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 8
  vec := { tbl := [(n6, false), (n47, false), (n57, false), (n65, false), (n73, false)],
           W := vecW ut vt, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n47, true)], W := tail7W ut vt, R := tail7R, w := .w16 }
  gs := [n93, n98, n103, n108, n113, n119, n125, n131]
  rds := 3

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut vt).check bd = true

end Sol.T16
