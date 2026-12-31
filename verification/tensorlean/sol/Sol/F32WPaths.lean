import Sol.F32WNodes
import Sol.F32WBody
import Sol.PathCheck
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 `where` kernel's paths

As for the three-input kernel (`F32TPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. The tail's runs end with one guard per element left (the condition of
the branch between the two inputs' loads). -/

namespace Sol.F32W
open Sol.F32W.N

/-- The launch parameters, by offset. -/
def params (c x y o n W T p44 sc sx sy so : ℤ) : Params :=
  [(0, .w64, c), (8, .w64, x), (16, .w64, y), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sc), (52, .w32, sx), (56, .w32, sy), (60, .w32, so)]

/-- What such a kernel does on each path. Guard `n6` says that the thread has no window, the next one that its
window is not full; the vector path's other guards test the inputs' alignment. -/
def kernel : Split where
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 4
  vec := { tbl := [(n6, false), (n45, false), (n53, false), (n63, false), (n71, false)],
           W := vecW, R := vecR, B := vecB }
  tail := { tbl := [(n6, false), (n45, true)], W := tailW, R := tailR, G := tailG }
  gs := [n82, n87, n92, n97]
  rds := 3

def bd : Stmt := Sol.F32WBody.whr

set_option maxRecDepth 100000 in
/-- Every path of the kernel does what `kernel` records. -/
theorem check : kernel.check bd = true := by decide +kernel

end Sol.F32W
