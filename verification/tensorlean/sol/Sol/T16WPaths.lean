import Sol.T16WNodes
import Sol.T16WBody
import Sol.F32Paths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The bf16 and fp16 `where` kernels' paths

As for the fp32 kernel (`F32WPaths.lean`), with windows of 8 elements: each path is a run of `pathExec`
with a decision table for the branch guards it meets, checked for both kernels. -/

namespace Sol.T16W
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w64, true), (32, .w32, true), (36, .w32, true),
   (40, .w32, true), (44, .w32, true), (48, .w32, true), (52, .w32, true), (56, .w32, true), (60, .w32, true)]

/-- The 8 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n91, n96, n101, n106, n111, n117, n123, n128]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n47, false), (n55, false), (n65, false), (n73, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n47, true)] ++ (List.range 8).map fun j => (tailGs.getD j n6, decide (m ≤ j))

/-- The window count is the parameter at offset 36. -/
def runWith (b : Stmt) (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 36) (F32.mkDec tbl) initPureRegs0 b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_exit (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b exitTbl) exitW exitR exitB exitG = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_vec (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b vecTbl) vecW vecR vecB vecG = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail0 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 0)) (tailW.take 0) (tailR.take 0) [] (tailG.take 0) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail1 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail2 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 2)) (tailW.take 2) (tailR.take 6) [] (tailG.take 2) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail3 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 3)) (tailW.take 3) (tailR.take 9) [] (tailG.take 3) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail4 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 4)) (tailW.take 4) (tailR.take 12) [] (tailG.take 4) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail5 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 5)) (tailW.take 5) (tailR.take 15) [] (tailG.take 5) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail6 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 6)) (tailW.take 6) (tailR.take 18) [] (tailG.take 6) = true := by
  rcases hb with rfl | rfl <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem chk_tail7 (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    F32.checkRun (runWith b (tailTbl 7)) (tailW.take 7) (tailR.take 21) [] (tailG.take 7) = true := by
  rcases hb with rfl | rfl <;> decide
theorem chk_nc (b : Stmt) (hb : b = Sol.T16WBody.whrB ∨ b = Sol.T16WBody.whrH) :
    PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync b = true := by
  rcases hb with rfl | rfl <;> decide

end Sol.T16W
