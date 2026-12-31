import Sol.F32Nodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 two-input kernel's paths, symbolic shapes -/

namespace Sol.F32
open N

/-- The launch parameters, by offset. -/
def params (a b o n W T p36 sa sb so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, o), (24, .w32, n), (28, .w32, W), (32, .w32, T), (36, .w32, p36),
   (40, .w32, sa), (44, .w32, sb), (48, .w32, so)]

/-- What an fp32 two-input kernel with the stored value `ut` does on each path. Guard `n6` says that the
thread has no window, `n45` that its window is not full; `n55` and `n63` test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0).specs
  offW := 28
  offT := 32
  K := 4
  vec := { tbl := [(n6, false), (n45, false), (n55, false), (n63, false)], W := vecW ut, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW ut, R := tailR }
  gs := [n74, n79, n84, n90]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel ut` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32
