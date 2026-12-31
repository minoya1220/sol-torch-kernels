import Sol.F32WBody
import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The fp32 `where` kernel's paths

As for the three-input kernel (`F32TPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. The tail's runs end with one guard per element left (the condition of
the branch between the two inputs' loads). -/

namespace Sol.F32W

/-- The launch parameters, by offset. -/
def params (c x y o n W T p44 sc sx sy so : ℤ) : Params :=
  [(0, .w64, c), (8, .w64, x), (16, .w64, y), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sc), (52, .w32, sx), (56, .w32, sy), (60, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := Sol.F32WBody.whr
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 4

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel from sample

def bd : Stmt := Sol.F32WBody.whr

set_option maxRecDepth 100000 in
/-- Every path of the kernel does what `kernel` records. -/
theorem check : kernel.check bd = true := by decide +kernel

end Sol.F32W
