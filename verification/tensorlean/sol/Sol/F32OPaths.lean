import Sol.F32ONodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 two-input kernel's paths, two outer dimensions

As for the one-outer-dimension kernel (`F32Paths.lean`): each path is a run of `pathExec` with a
decision table for the branch guards it meets. Both the window count (offset 28) and the first outer
size (offset 36) are divisors, rewritten by `nzRewrite2`. -/

namespace Sol.F32O
open Sol.F32O.N

/-- The launch parameters, by offset. -/
def params (a b o n W T S0 S1 sa0 sa1 sb0 sb1 so so1 : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T),
   (36, .w32, S0), (40, .w32, S1), (44, .w32, sa0), (48, .w32, sa1), (52, .w32, sb0), (56, .w32, sb1),
   (60, .w32, so), (64, .w32, so1)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  offS := 36
  K := 4
  vec := { tbl := [(n6, false), (n53, false), (n65, false), (n75, false)], W := vecW ut, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n53, true)], W := tailW ut, R := tailR }
  gs := [n86, n91, n96, n102]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32O
