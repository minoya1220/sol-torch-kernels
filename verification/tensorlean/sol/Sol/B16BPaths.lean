import Sol.B16BNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The 16-bit kernel's paths, second input broadcast along the row

As for the two-input kernel (`AddSymPaths.lean`): each path is a run of `pathExec` with a decision
table for the branch guards it meets. -/

namespace Sol.B16B
open Sol.B16B.N

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm → SymTerm) (vf : Nat → SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 8
  vec := { tbl := [(n6, false), (n47, false), (n57, false)], W := vecW vf, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n47, true)], W := tailW ut, R := tailR, w := .w16 }
  gs := [n76, n81, n86, n91, n96, n102, n108, n114]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) (vf : Nat → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut vf).check bd = true

end Sol.B16B
