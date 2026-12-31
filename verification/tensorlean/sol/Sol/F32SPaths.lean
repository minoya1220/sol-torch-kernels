import Sol.F32SNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 strided one-input kernel's paths

As for the two-input kernel (`F32Paths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. -/

namespace Sol.F32S
open Sol.F32S.N

/-- The launch parameters, by offset. -/
def params (a o n W T p28 sa so ss : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, p28),
   (32, .w32, sa), (36, .w32, so), (40, .w32, ss)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  K := 4
  vec := { tbl := [(n6, false), (n45, false)], W := vecW ut, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW ut, R := tailR }
  gs := [n70, n75, n80, n86]
  rds := 1

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32S
