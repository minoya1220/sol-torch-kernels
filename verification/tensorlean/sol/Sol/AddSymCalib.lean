import Sol.AddSymPaths
import Sol.AddMut
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert

/-! Calibration of the symbolic proof: the path checks it rests on, run on the two deliberately
wrong builds (lane offset, window stride), must fail. -/
namespace Sol.AddSymCalib
open Sol.AddSym Sol.AddSym.N

def runOn (body : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 28) (mkDec tbl) initPureRegs0 body

#eval checkRun (runOn Sol.AddBf16.body vecTbl) vecW vecR vecB vecG
#eval checkRun (runOn Sol.AddMut.mutLane vecTbl) vecW vecR vecB vecG
#eval checkRun (runOn Sol.AddMut.mutWindow vecTbl) vecW vecR vecB vecG
#eval (List.range 8).map fun m => checkRun (runOn Sol.AddMut.mutLane (tailTbl m))
  ((tail7W.take m)) (tail7R.take (2 * m)) [] []
#eval (List.range 8).map fun m => checkRun (runOn Sol.AddMut.mutWindow (tailTbl m))
  ((tail7W.take m)) (tail7R.take (2 * m)) [] []

-- The proof's vector-path step, attempted on the wrong builds: these must fail.
set_option maxRecDepth 100000 in
theorem lane_vec : checkRun (runOn Sol.AddMut.mutLane vecTbl) vecW vecR vecB vecG = true := by decide
set_option maxRecDepth 100000 in
theorem window_vec : checkRun (runOn Sol.AddMut.mutWindow vecTbl) vecW vecR vecB vecG = true := by decide
end Sol.AddSymCalib
