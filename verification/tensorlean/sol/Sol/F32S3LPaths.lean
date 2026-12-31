import Sol.F32S3Nodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 three-input kernel's paths, all inputs strided

As for the two-input kernel (`F32Paths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. -/

namespace Sol.F32S3L
open Sol.F32S3.N

/-- The launch parameters, by offset. -/
def params (a b d o n W T p44 sa sb sd so ssa ssb ssd : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, d), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, sd), (60, .w32, so), (64, .w32, ssa),
   (68, .w32, ssb), (72, .w32, ssd)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel (bt vt : SymTerm → SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 4
  vec := { tbl := [(n6, false), (n45, false)], W := vecW vt, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW bt, R := tailR }
  gs := [n98, n103, n108, n114]
  rds := 3

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (bt vt : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel bt vt).check bd = true

end Sol.F32S3L
