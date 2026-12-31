import Sol.EwAdd
import Sol.EwSub
import Sol.AddMut
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! Calibration of the generic proof: the per-kernel checks it rests on must fail on deliberately
wrong builds (lane offset, window stride) and on a kernel paired with the wrong operation. -/
namespace Sol.AddSymCalib
open Sol.AddSym Sol.AddSym.N

#eval (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.EwAdd.body (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec
#eval (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.AddMut.mutLane (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec
#eval (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.AddMut.mutWindow (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec
#eval (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.EwSub.body (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec
#eval (List.range 8).map fun m => (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.AddMut.mutWindow ((kernel Sol.EwAdd.ut Sol.EwAdd.vt).tailP m)

-- The proof's vector-path step, attempted on the wrong builds: these must fail.
set_option maxRecDepth 100000 in
theorem lane_vec : (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.AddMut.mutLane (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem window_vec : (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.AddMut.mutWindow (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec = true := by
  decide
set_option maxRecDepth 100000 in
theorem sub_as_add : (kernel Sol.EwAdd.ut Sol.EwAdd.vt).runs Sol.EwSub.body (kernel Sol.EwAdd.ut Sol.EwAdd.vt).vec = true := by
  decide
end Sol.AddSymCalib
