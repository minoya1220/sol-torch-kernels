import Sol.T16SNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit three-input kernel's paths, all three inputs strided

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.T16S
open Sol.T16S.N

/-- The launch parameters, by offset. -/
def params (a b e o n W T p44 sa sb se so ssa ssb sse : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, e), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, se), (60, .w32, so), (64, .w32, ssa),
   (68, .w32, ssb), (72, .w32, sse)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm → SymTerm → SymTerm) (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 8
  vec := { tbl := [(n6, false), (n47, false)], W := vecW ht, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n47, true)], W := tail7W ut, R := tail7R, w := .w16 }
  gs := [n114, n119, n124, n129, n134, n140, n146, n152]
  rds := 3

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm → SymTerm) (ht : SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut ht).check bd = true

end Sol.T16S
