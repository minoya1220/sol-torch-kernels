import Sol.F32WNodes
import Sol.F32WBody
import Sol.F32Paths
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StmtCert

/-! # The fp32 `where` kernel's paths

As for the three-input kernel (`F32TPaths.lean`): each path is a run of `pathExec` with a decision table
for the branch guards it meets. The tail's runs end with one guard per element left (the condition of
the branch between the two inputs' loads). -/

namespace Sol.F32W
open N

def block : Dim3 := ⟨256, 1, 1⟩
def ps : List ParamSpec :=
  [(0, .w64, true), (8, .w64, true), (16, .w64, true), (24, .w64, true), (32, .w32, true), (36, .w32, true),
   (40, .w32, true), (44, .w32, true), (48, .w32, true), (52, .w32, true), (56, .w32, true), (60, .w32, true)]

def bd : Stmt := Sol.F32WBody.whr

/-- The 4 element guards of the tail path, element `j` first. -/
def tailGs : List SymTerm := [n82, n87, n92, n97]

def exitTbl : List (SymTerm × Bool) := [(n6, true)]
def vecTbl : List (SymTerm × Bool) := [(n6, false), (n45, false), (n53, false), (n63, false), (n71, false)]
def tailTbl (m : Nat) : List (SymTerm × Bool) :=
  [(n6, false), (n45, true)] ++ (List.range 4).map fun j => (tailGs.getD j n6, decide (m ≤ j))

/-- The window count is the parameter at offset 36. -/
def runWith (tbl : List (SymTerm × Bool)) : Option PureExecResult :=
  pathExec block ps (nzRewrite 36) (F32.mkDec tbl) initPureRegs0 bd

set_option maxRecDepth 100000 in
theorem chk_exit : F32.checkRun (runWith exitTbl) exitW exitR exitB exitG = true := by decide
set_option maxRecDepth 100000 in
theorem chk_vec : F32.checkRun (runWith vecTbl) vecW vecR vecB vecG = true := by decide
set_option maxRecDepth 100000 in
theorem chk_tail0 : F32.checkRun (runWith (tailTbl 0)) (tailW.take 0) (tailR.take 0) [] (tailG.take 0) = true := by
  decide
set_option maxRecDepth 100000 in
theorem chk_tail1 : F32.checkRun (runWith (tailTbl 1)) (tailW.take 1) (tailR.take 3) [] (tailG.take 1) = true := by
  decide
set_option maxRecDepth 100000 in
theorem chk_tail2 : F32.checkRun (runWith (tailTbl 2)) (tailW.take 2) (tailR.take 6) [] (tailG.take 2) = true := by
  decide
set_option maxRecDepth 100000 in
theorem chk_tail3 : F32.checkRun (runWith (tailTbl 3)) (tailW.take 3) (tailR.take 9) [] (tailG.take 3) = true := by
  decide
theorem chk_nc : PtxSem.Symbolic.Reconstruct.StepVal.stmtIsNoCollAsync bd = true := by decide

end Sol.F32W
