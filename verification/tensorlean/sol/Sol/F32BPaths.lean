import Sol.F32BNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 kernel's paths, second input broadcast along the row

As for the two-input kernel (`F32Paths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. -/

namespace Sol.F32B
open Sol.F32B.N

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
  K := 4
  vec := { tbl := [(n6, false), (n45, false), (n55, false)], W := vecW vf, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW ut, R := tailR }
  gs := [n70, n75, n80, n86]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) (vf : Nat → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut vf).check bd = true

end Sol.F32B
