import Sol.B16MNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit two-input kernel's paths, first input contiguous and second strided

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.B16M
open Sol.B16M.N

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so ssb : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so), (52, .w32, ssb)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (bt : SymTerm → SymTerm → SymTerm) (vt : SymTerm → SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 8
  vec := { tbl := [(n6, false), (n47, false), (n57, false)], W := vecW vt, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n47, true)], W := tail7W bt, R := tail7R, w := .w16 }
  gs := [n89, n94, n99, n104, n109, n115, n121, n127]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (bt : SymTerm → SymTerm → SymTerm) (vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel bt vt).check bd = true

end Sol.B16M
