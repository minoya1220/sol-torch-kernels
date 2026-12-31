import Sol.CmpNxNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 comparison kernel's paths, the first input strided and the second contiguous, symbolic shapes

Each path is a run of `pathExec` with a decision table for the branch guards it meets; the Lean
kernel checks that each run's writes, reads, store bases and leftover guards are the recorded
ones (`N.vecW` etc.). -/

namespace Sol.CmpNx
open Sol.CmpNx.N

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so ssa : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, p36), (40, .w32, sa), (44, .w32, sb), (48, .w32, so), (52, .w32, ssa)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (cmp : Fn2) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 4
  vec := { tbl := [(n6, false), (n45, false), (n55, false)], W := vecW cmp, R := vecR }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW cmp, R := tailR, w := .w8 }
  gs := [n76, n81, n86, n91]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (cmp : Fn2) : Prop where
  check : (kernel cmp).check bd = true

end Sol.CmpNx
