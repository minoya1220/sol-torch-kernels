import Sol.V1HTNodes
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The vector-width-1 16-bit kernel's paths

Three paths: the thread has no row (`t ≥ T`), its element is in the row (`0 ≤ r < n`), or it is not.
Each is a run of `pathExec` with a decision table for the branch guards it meets. -/

namespace Sol.V1HT
open Sol.V1HT.N

/-- The launch parameters, by offset. -/
def params (a b e o n W T p44 sa sb se so : ℤ) : Params :=
  [(0, .w64, a), (8, .w64, b), (16, .w64, e), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sa), (52, .w32, sb), (56, .w32, se), (60, .w32, so)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is past the row's end. -/
def kernel (u : SymTerm → SymTerm → SymTerm → SymTerm) : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 1
  vec := { tbl := [(n6, false), (n19, false)], W := workW u, R := workR, w := .w16 }
  tail := { tbl := [(n6, false), (n19, true)], w := .w16 }
  gs := []

/-- What the template needs from one kernel `bd`: every path does what `kernel` records. -/
structure PathsOk (bd : Stmt) (u : SymTerm → SymTerm → SymTerm → SymTerm) : Prop where
  check : (kernel u).check bd = true

end Sol.V1HT
