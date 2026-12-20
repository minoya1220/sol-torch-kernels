import Sol.EwAdd
import Sol.EwSub
import Sol.AddMut
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! Calibration of the generic proof: the per-kernel checks it rests on must fail on deliberately
wrong builds (lane offset, window stride) and on a kernel paired with the wrong operation. -/
namespace Sol.AddSymCalib
open Sol.AddSym Sol.AddSym.N

#eval checkRun (runWith Sol.EwAdd.body vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG
#eval checkRun (runWith Sol.AddMut.mutLane vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG
#eval checkRun (runWith Sol.AddMut.mutWindow vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG
#eval checkRun (runWith Sol.EwSub.body vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG
#eval (List.range 8).map fun m => checkRun (runWith Sol.AddMut.mutWindow (tailTbl m))
  ((tail7W Sol.EwAdd.ut Sol.EwAdd.vt).take m) (tail7R.take (2 * m)) [] []

-- The proof's vector-path step, attempted on the wrong builds: these must fail.
set_option maxRecDepth 100000 in
theorem lane_vec : checkRun (runWith Sol.AddMut.mutLane vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : checkRun (runWith Sol.AddMut.mutWindow vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : checkRun (runWith Sol.EwSub.body vecTbl) (vecW Sol.EwAdd.ut Sol.EwAdd.vt) vecR vecB vecG = true := by
  decide
end Sol.AddSymCalib
