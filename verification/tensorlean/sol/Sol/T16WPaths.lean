import Sol.T16WBody
import Sol.Record
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StmtCert PtxSem.Symbolic.Reconstruct.PureCert

/-! # The bf16 and fp16 `where` kernels' paths

As for the fp32 kernel (`F32WPaths.lean`), with windows of 8 elements: each path is a run of `pathExec`
with a decision table for the branch guards it meets, checked for both kernels. -/

namespace Sol.T16W

/-- The launch parameters, by offset. -/
def params (c x y o n W T p44 sc sx sy so : ℤ) : Params :=
  [(0, .w64, c), (8, .w64, x), (16, .w64, y), (24, .w64, o), (32, .w32, n), (36, .w32, W), (40, .w32, T),
   (44, .w32, p44), (48, .w32, sc), (52, .w32, sx), (56, .w32, sy), (60, .w32, so)]

/-- The kernel that the paths are recorded from. -/
def sample : Sample where
  body := Sol.T16WBody.whrB
  ps := (params 0 0 0 0 0 0 0 0 0 0 0 0).specs
  offW := 36
  offT := 40
  K := 8
  w := .w16

/-- What such a kernel does on each path. Recorded from `sample`. -/
record_paths kernel from sample

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem checkB : kernel.check Sol.T16WBody.whrB = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem checkH : kernel.check Sol.T16WBody.whrH = true := by decide +kernel

/-- Every path of the two kernels does what `kernel` records. -/
theorem check {b : Stmt} (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) : kernel.check b = true := by
  rcases hb with rfl | rfl
  exacts [checkB, checkH]

end Sol.T16W
