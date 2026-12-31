import Sol.UsBNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit strided one-input kernel's paths

As for the contiguous one-input kernel (`UnSymPaths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. -/

namespace Sol.UsB
open Sol.UsB.N

/-- The launch parameters, by offset. -/
def params (a o n W T p28 sa so ss : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, p28),
   (32, .w32, sa), (36, .w32, so), (40, .w32, ss)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm) (pt : SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  K := 8
  vec := { tbl := [(n6, false), (n47, false)], W := vecW pt, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n47, true)], W := tail7W ut, R := tail7R, w := .w16 }
  gs := [n78, n83, n88, n93, n98, n104, n110, n116]
  rds := 1

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm) (pt : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut pt).check bd = true

end Sol.UsB
