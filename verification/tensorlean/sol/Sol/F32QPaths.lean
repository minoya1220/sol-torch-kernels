import Sol.F32QNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 one-input kernel's paths, two outer dimensions

As for the two-input kernel (`F32OPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. Both the window count (offset 20) and the first outer size (offset 28)
are divisors, rewritten by `nzRewrite2`. -/

namespace Sol.F32Q
open Sol.F32Q.N

/-- The launch parameters, by offset. -/
def params (a o n W T S0 S1 sa0 sa1 so so1 : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, o), (16, .w32, n), (20, .w32, W), (24, .w32, T), (28, .w32, S0),
   (32, .w32, S1), (36, .w32, sa0), (40, .w32, sa1), (44, .w32, so), (48, .w32, so1)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 20
  offT := 24
  offS := 28
  K := 4
  vec := { tbl := [(n6, false), (n53, false), (n65, false)], W := vecW ut, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n53, true)], W := tailW ut, R := tailR }
  gs := [n75, n80, n85, n91]
  rds := 1

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32Q
