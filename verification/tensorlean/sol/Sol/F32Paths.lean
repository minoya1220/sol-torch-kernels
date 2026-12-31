import Sol.F32Nodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 two-input kernel's paths, symbolic shapes -/

namespace Sol.F32
open N

def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w32, true), (28, .w32, true),
   (32, .w32, true), (36, .w32, true), (40, .w32, true), (44, .w32, true), (48, .w32, true)]

/-- What an fp32 two-input kernel with the stored value `ut` does on each path. Guard `n6` says that the
thread has no window, `n45` that its window is not full; `n55` and `n63` test the inputs' alignment. -/
def kernel (ut : SymTerm → SymTerm → SymTerm) : Split where
  ps := ps
  rm := nzRewrite 28
  K := 4
  exit := [(n6, true)]
  vec := { tbl := [(n6, false), (n45, false), (n55, false), (n63, false)], W := vecW ut, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW ut, R := tailR }
  gs := [n74, n79, n84, n90]
  rds := 2

/-- What the template needs from one kernel `bd`: every path does what `kernel ut` records. -/
structure PathsOk (bd : Stmt) (ut : SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel ut).check bd = true

end Sol.F32
